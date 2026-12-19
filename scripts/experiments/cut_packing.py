"""Sparse dual ascent for directed Steiner hypergraphs with integer prices.

Run `python3 -m scripts.experiments.packing_benchmark` for comparisons.
All solvers take a Task, represented by bit masks. No traversal over vertex
subsets is used by the solvers.
"""

from fractions import Fraction
from math import ceil, inf

from scripts.experiments.automatic_rank import distances, trim
from scripts.steiner_sharing import Task, bits


def crossing(task, side):
    """Edge IDs crossing out of a source side."""
    return [i for i, (tail, head, _) in enumerate(task.edges)
            if not tail & ~side and head & ~side]


def check(task, packing):
    """Check the sparse dual in exact arithmetic, independently of its origin."""
    remaining = [w for _, _, w in task.edges]
    if any(not isinstance(w, int) for w in remaining):
        raise ValueError("Ceiling certificates require integer edge prices")
    for side, price in packing.items():
        if (side < 0 or task.sources & ~side or not task.targets & ~side
                or not isinstance(price, (int, Fraction)) or price < 0):
            raise ValueError("Invalid cut or price")
        for i in crossing(task, side):
            remaining[i] -= price
            if remaining[i] < 0:
                raise ValueError("Cut charges exceed the edge price")
    return sum(packing.values()), {i for i, cost in enumerate(remaining) if not cost}


def support(task):
    domain = task.sources | task.targets
    for t, h, _ in task.edges:
        domain |= t | h
    return domain


def thresholds(task, dist):
    """Compressed nested chain certificate, including the final interval."""
    cap = max((dist[v] for v in bits(task.targets)), default=0)
    result = {}
    prev = 0
    for level in sorted({x for x in dist.values() if 0 < x <= cap}):
        side = sum(v for v, d in dist.items() if d < level)
        result[side] = level - prev
        prev = level
    return result


def block(task, tight, outside, allowed, order):
    """Grow a sink side until all tight incoming operations have a blocked input."""
    while True:
        for i in tight:
            tail, head, _ = task.edges[i]
            if head & outside and not tail & outside:
                choices = tail & allowed
                if not choices:
                    return None
                outside |= min(bits(choices), key=order)
                break
        else:
            return outside


def ascent(task: Task, dist, rule="far", nested=False):
    """One nested chain or a restart from a missing terminal after every debit.

    Precondition: the full graph reaches all targets. On restart, each blocked
    input must lie outside the *current* tight closure. Thus no saturated edge
    can force an early stop. Every debit saturates at least one new edge.
    """
    domain = support(task)
    order = {"far": lambda v: (-dist.get(v, inf), v),
             "near": lambda v: (dist.get(v, inf), v),
             "first": lambda v: v}[rule]
    residual = [w for _, _, w in task.edges]
    cuts = {}
    outside = 0
    while True:
        tight = [i for i, w in enumerate(residual) if not w]
        reach = task.closure(paid=set(tight))
        missing = task.targets & ~reach
        if not missing:
            return cuts
        if not nested or not outside:
            outside = max(bits(missing), key=dist.get)
        allowed = domain & ~(task.sources if nested else reach)
        outside = block(task, tight, outside, allowed, order)
        if outside is None:
            assert nested
            return cuts
        side = domain ^ outside
        incoming = crossing(task, side)
        if not incoming:
            raise ValueError("No feasible solution")
        delta = min(residual[i] for i in incoming)
        assert delta > 0 and side not in cuts
        cuts[side] = delta
        for i in incoming:
            residual[i] -= delta


def simultaneous(task):
    """Raise the undominated cuts in a sample from the missing terminals.

    Each round uses only the current tight closure. With overlapping sources
    of supply, keeping fractions can improve on every integral dual.
    """
    domain = support(task)
    residual = [Fraction(w) for _, _, w in task.edges]
    cuts = {}
    while True:
        tight = [i for i, r in enumerate(residual) if not r]
        reach = task.closure(paid=set(tight))
        missing = task.targets & ~reach
        if not missing:
            return cuts
        sides = {}
        for t in bits(missing):
            outside = block(task, tight, t, domain & ~reach, int)
            assert outside is not None
            side = domain ^ outside
            incoming = frozenset(crossing(task, side))
            if not incoming:
                raise ValueError("No feasible solution")
            sides[incoming] = side
        # A strict superset burdens more edges for the same objective gain.
        active = [s for s in sides if not any(other < s for other in sides)]
        loads = [0] * len(residual)
        for s in active:
            for i in s:
                loads[i] += 1
        delta = min(residual[i] / n for i, n in enumerate(loads) if n)
        assert delta > 0
        for s in active:
            cuts[sides[s]] = delta
            for i in s:
                residual[i] -= delta


def packing_solution(task, candidates):
    """Best checked dual and an optimal paid-edge witness if the gap closes."""
    packing, best, paid, upper = {}, 0, None, inf
    for cuts in candidates:
        lower, tight = check(task, cuts)
        if lower > best:
            best, packing = lower, cuts
        selected = trim(task, tight)
        if selected is not None:
            cost = sum(task.edges[i][2] for i in selected)
            if cost < upper:
                upper, paid = cost, selected
    return packing, paid if ceil(best) == upper else None


def certificate(task):
    """Return a sparse packing and an optional matching set of paid edge IDs."""
    dist = distances(task, [w for _, _, w in task.edges])
    if any(t not in dist for t in bits(task.targets)):
        return None, None
    packs = [thresholds(task, dist), simultaneous(task)]
    packs.extend(ascent(task, dist, rule) for rule in ("far", "near", "first"))
    return packing_solution(task, packs)


def solve(task):
    """An integer lower bound and, on success, optimal paid edge IDs."""
    packing, paid = certificate(task)
    return (inf if packing is None else ceil(sum(packing.values()))), paid
