"""Sparse dual ascent for directed Steiner hypergraphs with integer prices.

The public API is unchanged. Internally, the refutation-style ascent, blocking,
cut-crossing and closure routines use adjacency indices and incremental tight
sets instead of rescanning every edge. `check` remains an independent exact
integer verifier that does not use the index (or any solver state).
"""

from fractions import Fraction
from heapq import heappop, heappush
from math import ceil, inf
from random import Random

from scripts.experiments.automatic_rank import distances
from scripts.steiner_sharing import Task, bits


def _crossing_scan(task, side):
    """Direct crossing scan, kept independent of the adjacency index."""
    return [i for i, (tail, head, _) in enumerate(task.edges)
            if not tail & ~side and head & ~side]


class _Index:
    """Adjacency lists and bit masks for one immutable Task."""

    __slots__ = ("task", "edges", "E", "sources", "targets", "domain",
                 "tails", "heads", "costs", "tail_counts", "edge_bits",
                 "tail_to_edges", "head_to_edges", "zero_mask", "positive_mask")

    def __init__(self, task: Task):
        self.task = task
        self.edges = task.edges
        self.E = len(task.edges)
        self.sources = task.sources
        self.targets = task.targets
        self.tails = [t for t, _, _ in task.edges]
        self.heads = [h for _, h, _ in task.edges]
        self.costs = [w for _, _, w in task.edges]
        self.tail_counts = [t.bit_count() for t in self.tails]
        self.edge_bits = [1 << i for i in range(self.E)]
        tail_to_edges = {}
        head_to_edges = {}
        zero_mask = 0
        for i, (t, h, w) in enumerate(task.edges):
            b = 1 << i
            if not w:
                zero_mask |= b
            for v in bits(t):
                tail_to_edges.setdefault(v, []).append(i)
            for v in bits(h):
                head_to_edges.setdefault(v, []).append(i)
        self.tail_to_edges = tail_to_edges
        self.head_to_edges = head_to_edges
        self.zero_mask = zero_mask
        full = (1 << self.E) - 1
        self.positive_mask = full ^ zero_mask
        domain = task.sources | task.targets
        for t, h, _ in task.edges:
            domain |= t | h
        self.domain = domain


def _forward(idx: _Index, cand: int, *, early=False, want_fired=False):
    """Forward chaining over candidate edges (a bit mask of edge IDs).

    Returns `(reached, fired)`; `fired` is only populated when requested.
    When `early` is set, stop as soon as all targets are reached.
    """
    E = idx.E
    reached = idx.sources
    fired = 0
    rem = [0] * E
    tails = idx.tails
    heads = idx.heads
    tail_counts = idx.tail_counts
    m = cand
    while m:
        b = m & -m
        i = b.bit_length() - 1
        m ^= b
        if tail_counts[i]:
            rem[i] = tail_counts[i]
        else:
            reached |= heads[i]
            if want_fired:
                fired |= b
    targets = idx.targets
    if early and not (targets & ~reached):
        return reached, fired
    tail_to_edges = idx.tail_to_edges
    edge_bits = idx.edge_bits
    queue = list(bits(reached))
    pos = 0
    while pos < len(queue):
        v = queue[pos]
        pos += 1
        for i in tail_to_edges.get(v, ()):
            if not (cand & edge_bits[i]):
                continue
            r = rem[i] - 1
            rem[i] = r
            if r == 0:
                if want_fired:
                    fired |= edge_bits[i]
                new = heads[i] & ~reached
                if new:
                    reached |= new
                    queue.extend(bits(new))
        if early and not (targets & ~reached):
            return reached, fired
    return reached, fired


def _add_tight(idx: _Index, adj: dict, i: int):
    heads = idx.heads
    for v in bits(heads[i]):
        adj.setdefault(v, []).append(i)


def crossing(task, side):
    """Edge IDs crossing out of a source side (adjacency-indexed)."""
    idx = _Index(task)
    outside = idx.domain & ~side
    return _crossing_outside(idx, outside)


def _crossing_outside(idx: _Index, outside: int):
    """Edges with tail disjoint from `outside` and head intersecting it."""
    heads_adj = idx.head_to_edges
    tails = idx.tails
    seen = set()
    result = []
    for v in bits(outside):
        for i in heads_adj.get(v, ()):
            if i in seen:
                continue
            seen.add(i)
            if not (tails[i] & outside):
                result.append(i)
    return result


def check(task, packing):
    """Check the sparse dual in exact arithmetic, independently of its origin."""
    remaining = [w for _, _, w in task.edges]
    if any(not isinstance(w, int) for w in remaining):
        raise ValueError("Ceiling certificates require integer edge prices")
    for side, price in packing.items():
        if (side < 0 or task.sources & ~side or not task.targets & ~side
                or not isinstance(price, (int, Fraction)) or price < 0):
            raise ValueError("Invalid cut or price")
        for i in _crossing_scan(task, side):
            remaining[i] -= price
            if remaining[i] < 0:
                raise ValueError("Cut charges exceed the edge price")
    return sum(packing.values()), {i for i, cost in enumerate(remaining) if not cost}


def support(task):
    domain = task.sources | task.targets
    for t, h, _ in task.edges:
        domain |= t | h
    return domain


def thresholds(task, dist, *, _index=None):
    """Compressed nested chain certificate, including the final interval."""
    cap = max((dist[v] for v in bits(task.targets)), default=0)
    result = {}
    prev = 0
    for level in sorted({x for x in dist.values() if 0 < x <= cap}):
        side = sum(v for v, d in dist.items() if d < level)
        result[side] = level - prev
        prev = level
    return result


def _block(idx: _Index, tight_head_adj: dict, outside: int, allowed: int, order):
    """Grow a sink side until all tight incoming operations have a blocked input.

    Only tight edges whose head meets the outside are indexed through
    `tight_head_adj` (head vertex -> tight edge IDs). A min-heap keeps the
    original smallest-tight-edge-ID priority of the scan implementation.
    """
    tails = idx.tails
    edge_bits = idx.edge_bits
    heap = []
    seen = 0

    def discover(vertices):
        nonlocal seen
        for v in bits(vertices):
            for i in tight_head_adj.get(v, ()):
                b = edge_bits[i]
                if seen & b:
                    continue
                seen |= b
                if not (tails[i] & outside):
                    heappush(heap, i)

    discover(outside)
    while heap:
        i = heappop(heap)
        tail = tails[i]
        if tail & outside:
            continue
        choices = tail & allowed
        if not choices:
            return None
        u = min(bits(choices), key=order)
        outside |= u
        discover(u)
    return outside


def block(task, tight, outside, allowed, order):
    """Compatibility wrapper for the adjacency-indexed blocker."""
    idx = _Index(task)
    adj = {}
    tight_set = set(tight)
    for i in tight_set:
        _add_tight(idx, adj, i)
    return _block(idx, adj, outside, allowed, order)


def _ascent(idx: _Index, dist, rule="far", nested=False):
    domain = idx.domain
    order = {"far": lambda v: (-dist.get(v, inf), v),
             "near": lambda v: (dist.get(v, inf), v),
             "first": lambda v: v}[rule]
    residual = list(idx.costs)
    E = idx.E
    tight_mask = 0
    tight_head_adj = {}
    for i, w in enumerate(residual):
        if not w:
            tight_mask |= idx.edge_bits[i]
            _add_tight(idx, tight_head_adj, i)
    cuts = {}
    outside = 0
    while True:
        reach = _forward(idx, tight_mask)[0]
        missing = idx.targets & ~reach
        if not missing:
            return cuts
        if not nested or not outside:
            outside = max(bits(missing), key=dist.get)
        allowed = domain & ~(idx.sources if nested else reach)
        outside = _block(idx, tight_head_adj, outside, allowed, order)
        if outside is None:
            assert nested
            return cuts
        side = domain ^ outside
        incoming = _crossing_outside(idx, outside)
        if not incoming:
            raise ValueError("No feasible solution")
        delta = min(residual[i] for i in incoming)
        assert delta > 0 and side not in cuts
        cuts[side] = delta
        for i in incoming:
            residual[i] -= delta
            if not residual[i]:
                b = idx.edge_bits[i]
                if not tight_mask & b:
                    tight_mask |= b
                    _add_tight(idx, tight_head_adj, i)


def ascent(task: Task, dist, rule="far", nested=False, *, _index=None):
    """One nested chain or a restart from a missing terminal after every debit.

    Precondition: the full graph reaches all targets. On restart, each blocked
    input must lie outside the *current* tight closure. Thus no saturated edge
    can force an early stop. Every debit saturates at least one new edge.
    """
    idx = _index if _index is not None else _Index(task)
    return _ascent(idx, dist, rule, nested)


def _simultaneous(idx: _Index):
    domain = idx.domain
    residual = [Fraction(w) for w in idx.costs]
    E = idx.E
    tight_mask = 0
    tight_head_adj = {}
    for i, r in enumerate(residual):
        if not r:
            tight_mask |= idx.edge_bits[i]
            _add_tight(idx, tight_head_adj, i)
    cuts = {}
    while True:
        reach = _forward(idx, tight_mask)[0]
        missing = idx.targets & ~reach
        if not missing:
            return cuts
        sides = {}
        for t in bits(missing):
            outside = _block(idx, tight_head_adj, t, domain & ~reach, int)
            assert outside is not None
            side = domain ^ outside
            incoming = frozenset(_crossing_outside(idx, outside))
            if not incoming:
                raise ValueError("No feasible solution")
            sides[incoming] = side
        # A strict superset burdens more edges for the same objective gain.
        active = [s for s in sides if not any(other < s for other in sides)]
        loads = {}
        for s in active:
            for i in s:
                loads[i] = loads.get(i, 0) + 1
        delta = min(residual[i] / n for i, n in loads.items())
        assert delta > 0
        for s in active:
            cuts[sides[s]] = delta
            for i in s:
                residual[i] -= delta
                if not residual[i]:
                    b = idx.edge_bits[i]
                    if not tight_mask & b:
                        tight_mask |= b
                        _add_tight(idx, tight_head_adj, i)


def simultaneous(task, *, _index=None):
    """Raise the undominated cuts in a sample from the missing terminals.

    Each round uses only the current tight closure. With overlapping sources
    of supply, keeping fractions can improve on every integral dual.
    """
    idx = _index if _index is not None else _Index(task)
    return _simultaneous(idx)


def _multi_order_keys(idx: _Index, dist, seed: int, n_orders: int):
    """Deterministic collection of blocking-input priority orders."""
    rng = Random(seed)
    verts = list(bits(idx.domain))
    keys = [
        lambda v: (-dist.get(v, inf), v),   # far
        lambda v: (dist.get(v, 0), v),      # near (missing entries first)
        lambda v: v,                         # smallest vertex mask
    ]
    for _ in range(n_orders):
        w = rng.choice([0, 0.5, 1, 2, 4, 8])
        noise = {v: rng.random() * max(w, 0.01) for v in verts}
        if w == 0:
            perm = verts[:]
            rng.shuffle(perm)
            rank = {v: i for i, v in enumerate(perm)}
            keys.append(lambda v, rank=rank: rank.get(v, 0))
        else:
            keys.append(
                lambda v, noise=noise: (dist.get(v, inf) + noise.get(v, 0), v))
    return keys


def _multi_simultaneous(idx: _Index, dist, seed: int, n_orders: int):
    """Simultaneous fractional ascent over several blocking cuts per round.

    For a single missing target different blocking priority orders produce
    distinct source sides. Raising all inclusion-minimal crossing sets at the
    same rate can use fractional prices that one-cut-at-a-time integer ascent
    cannot reach, and also exposes alternative tight feasible witnesses.
    """
    domain = idx.domain
    keyfuncs = _multi_order_keys(idx, dist, seed, n_orders)
    residual = [Fraction(w) for w in idx.costs]
    tight_mask = 0
    tight_head_adj = {}
    for i, r in enumerate(residual):
        if not r:
            tight_mask |= idx.edge_bits[i]
            _add_tight(idx, tight_head_adj, i)
    cuts = {}
    while True:
        reach = _forward(idx, tight_mask)[0]
        missing = idx.targets & ~reach
        if not missing:
            return cuts
        sides = {}
        allowed = domain & ~reach
        for t in bits(missing):
            for key in keyfuncs:
                outside = _block(idx, tight_head_adj, t, allowed, key)
                if outside is None:
                    continue
                side = domain ^ outside
                incoming = frozenset(_crossing_outside(idx, outside))
                if not incoming:
                    raise ValueError("No feasible solution")
                sides[incoming] = side
        active = [s for s in sides if not any(other < s for other in sides)]
        loads = {}
        for s in active:
            for i in s:
                loads[i] = loads.get(i, 0) + 1
        delta = min(residual[i] / n for i, n in loads.items())
        assert delta > 0
        for s in active:
            side = sides[s]
            cuts[side] = cuts.get(side, 0) + delta
            for i in s:
                residual[i] -= delta
                if not residual[i]:
                    b = idx.edge_bits[i]
                    if not tight_mask & b:
                        tight_mask |= b
                        _add_tight(idx, tight_head_adj, i)


def multi_cut_packing(task, dist=None, *, seeds=(0, 1, 2), n_orders=8,
                      _index=None):
    """Return best (checked) sparse packing across multi-cut seeds plus witness.

    This extends `evaluate` with a fractional simultaneous ascent that samples
    several blocking orders per round. It is used for residual instances after
    the standard candidate set; zero-gap primal/dual pairs certify OPT.
    """
    idx = _index if _index is not None else _Index(task)
    if dist is None:
        dist = distances(task, idx.costs)
    best_lower = 0
    best_packing = {}
    best_seed = None
    best_upper = inf
    best_witness = None
    for seed in seeds:
        cuts = _multi_simultaneous(idx, dist, seed, n_orders)
        lower, tight = check(task, cuts)
        if lower > best_lower:
            best_lower, best_packing, best_seed = lower, cuts, seed
        selected = trim_fast(idx, tight)
        if selected is not None:
            cost = sum(idx.costs[i] for i in selected)
            if cost < best_upper:
                best_upper, best_witness = cost, selected
    return {
        "packing": best_packing,
        "lower": best_lower,
        "cuts": len(best_packing),
        "upper": best_upper,
        "witness": best_witness,
        "seed": best_seed,
    }


def _relevant(idx: _Index, paid_mask: int, *, reached=None, fired=None):
    """Positive paid edges that can occur in a derivation of a target.

    Uses forward firing followed by backward reachability from the targets over
    fired edges. Edges outside the result cannot contribute to any target
    derivation and can be removed without changing feasibility.
    """
    if reached is None or fired is None:
        reached, fired = _forward(idx, idx.zero_mask | paid_mask,
                                  want_fired=True)
    targets = idx.targets
    if targets & ~reached:
        return 0, reached, fired
    B = targets
    rel_mask = 0
    head_to_edges = idx.head_to_edges
    edge_bits = idx.edge_bits
    tails = idx.tails
    queue = list(bits(targets))
    pos = 0
    while pos < len(queue):
        v = queue[pos]
        pos += 1
        for i in head_to_edges.get(v, ()):
            b = edge_bits[i]
            if not (fired & b) or (rel_mask & b):
                continue
            rel_mask |= b
            new = tails[i] & ~B
            if new:
                B |= new
                queue.extend(bits(new))
    return rel_mask & paid_mask, reached, fired


def trim_fast(idx: _Index, selected):
    """Reverse deletion, using relevance filtering and an indexed closure."""
    paid_mask = 0
    for i in selected:
        if idx.costs[i]:
            paid_mask |= idx.edge_bits[i]
    if not paid_mask:
        reached, _ = _forward(idx, idx.zero_mask, early=True)
        return () if not (idx.targets & ~reached) else None
    rel_mask, reached, fired = _relevant(idx, paid_mask)
    if idx.targets & ~reached:
        return None
    paid_mask = rel_mask
    for i in sorted(i for i in range(idx.E) if paid_mask & idx.edge_bits[i]):
        trial = paid_mask ^ idx.edge_bits[i]
        reached, _ = _forward(idx, idx.zero_mask | trial, early=True)
        if not (idx.targets & ~reached):
            paid_mask = trial
    return tuple(i for i in range(idx.E) if paid_mask & idx.edge_bits[i])


def _evaluate(task: Task, idx: _Index):
    dist = distances(task, idx.costs)
    if any(t not in dist for t in bits(task.targets)):
        return None
    packs = {
        "chain": thresholds(task, dist),
        "simultaneous": _simultaneous(idx),
    }
    for rule in ("far", "near", "first"):
        packs[rule] = _ascent(idx, dist, rule)
    best = 0
    packing = {}
    best_rule = None
    upper = inf
    witness = None
    details = {}
    for name, cuts in packs.items():
        lower, tight = check(task, cuts)
        details[name] = {"lower": lower, "cuts": len(cuts)}
        if lower > best:
            best, packing, best_rule = lower, cuts, name
        selected = trim_fast(idx, tight)
        if selected is not None:
            cost = sum(idx.costs[i] for i in selected)
            if cost < upper:
                upper, witness = cost, selected
    return {
        "packing": packing,
        "lower": best,
        "cuts": len(packing),
        "upper": upper,
        "witness": witness,
        "rule": best_rule,
        "candidates": details,
    }


def evaluate(task: Task, *, _index=None):
    """Return the best checked packing plus the best trimmed feasible witness.

    Unlike `certificate`, the witness is returned even when `ceil(lower) < upper`.
    """
    idx = _index if _index is not None else _Index(task)
    return _evaluate(task, idx)


def packing_solution(task, candidates):
    """Best checked dual and an optimal paid-edge witness if the gap closes."""
    idx = _Index(task)
    packing, best, paid, upper = {}, 0, None, inf
    for cuts in candidates:
        lower, tight = check(task, cuts)
        if lower > best:
            best, packing = lower, cuts
        selected = trim_fast(idx, tight)
        if selected is not None:
            cost = sum(task.edges[i][2] for i in selected)
            if cost < upper:
                upper, paid = cost, selected
    return packing, paid if ceil(best) == upper else None


def certificate(task):
    """Return a sparse packing and an optional matching set of paid edge IDs."""
    result = evaluate(task)
    if result is None:
        return None, None
    if ceil(result["lower"]) == result["upper"]:
        return result["packing"], result["witness"]
    return result["packing"], None


def solve(task):
    """An integer lower bound and, on success, optimal paid edge IDs."""
    packing, paid = certificate(task)
    return (inf if packing is None else ceil(sum(packing.values()))), paid
