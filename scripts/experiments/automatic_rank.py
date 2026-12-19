"""Automatic binary rank bound for a one-shot directed Steiner task.

Run from the repository root with
    python3 -m scripts.experiments.automatic_rank

This file uses only the Python standard library. Run the companion
cut_packing module for comparisons on the existing benchmark generators.
"""
from math import inf
from random import Random

from scripts.steiner_sharing import Task, bits, insert_row


def required(task, domain):
    return [v for v in bits(domain & ~task.sources)
            if task.targets & ~task.closure(avoid=v)]


def automatic_rank(task: Task):
    """Return (lower bound, optional optimal paid-edge IDs).

    Vertex IDs are bit positions, so a set is also the XOR of its basis rows.
    Free outputs inherit the tail sum. The fresh outputs of one paid operation
    share its first fresh bit. The relations constrain a relaxation only.
    """
    domain = task.closure()
    if task.targets & ~domain:
        return inf, None
    fixed = {s: s for s in bits(task.sources)}
    offers = []
    for i, (tail, head, cost) in enumerate(task.edges):
        fresh = head & ~(task.sources | tail)
        signal = (fresh & -fresh) if cost else 0
        known = signal if cost else tail
        for v in bits(fresh):
            insert_row(fixed, v ^ known)
        if signal:
            offers.append((cost, i, signal))
    # Any solution must also supply each fact whose deletion blocks a target.
    granted = fixed.copy()
    for v in required(task, domain):
        insert_row(granted, v)

    chosen = set()
    full = residual = 0
    # Lean's reverse scan breaks equal-price ties by decreasing edge ID.
    for cost, i, signal in sorted(offers, key=lambda e: (e[0], -e[1])):
        if insert_row(fixed, signal):
            full += cost
            chosen.add(i)
        if insert_row(granted, signal):
            assert i in chosen
            chosen.remove(i)
            residual += cost
    assert full >= residual
    witness = None
    if not task.targets & ~task.closure(paid=chosen):
        witness = tuple(sorted(chosen))
    return full - residual, witness


def distances(task: Task, prices):
    """Chain distances on an explicit table. Missing entries mean infinity."""
    dist = {v: 0 for v in bits(task.sources)}
    while True:
        changed = False
        for (tail, head, _), price in zip(task.edges, prices, strict=True):
            assert price >= 0
            val = price + max((dist.get(v, inf) for v in bits(tail)), default=0)
            for v in bits(head):
                if val < dist.get(v, inf):
                    dist[v] = val
                    changed = True
        if not changed:
            return dist


def trim(task, selected):
    """Reverse deletion, keeping all free edges implicit in the witness."""
    paid = {i for i in selected if task.edges[i][2]}
    if task.targets & ~task.closure(paid=paid):
        return None
    for i in sorted(paid):
        if not task.targets & ~task.closure(paid=paid - {i}):
            paid.remove(i)
    return tuple(sorted(paid))


def mandatory_price(task: Task):
    """Reserve each forced fact's cheapest singleton price, then reuse only
    residual prices in the chain potential. Check exactness by forward closure.
    A multi-output producer gives its outputs no individual price guarantee.
    """
    domain = task.closure()
    if task.targets & ~domain:
        return inf, None
    fees = {v: inf for v in required(task, domain)}
    for _, head, w in task.edges:
        for v in bits(head):
            if v in fees:
                fees[v] = min(fees[v], w if head == v else 0)
    fixed = sum(fees.values())
    residual = [w - sum(fees.get(v, 0) for v in bits(h)) for _, h, w in task.edges]
    tight = {i for i, r in enumerate(residual) if r == 0}
    witness = trim(task, tight)
    dist = distances(task, residual)
    extra = max((dist[v] for v in bits(task.targets)), default=0)
    assert (witness is not None) == (extra == 0)
    return fixed + extra, witness


def combined(task: Task):
    """Three bounds and a matching witness when either exactness test succeeds."""
    rank, first = automatic_rank(task)
    priced, second = mandatory_price(task)
    dist = distances(task, [w for _, _, w in task.edges])
    chain = max((dist.get(t, inf) for t in bits(task.targets)), default=0)
    return max(rank, priced, chain), first if first is not None else second


def relabelled_xor(d, rng, *, single_target=False):
    """All ordered pairs, with an optional binary AND tree over the nonzero leaves."""
    n = 1 << d
    vertices = [1 << i for i in range(2 * n - 2 if single_target else n)]
    rng.shuffle(vertices)
    v = vertices[:n]
    edges = [(v[0], u, 1) for u in v[1:]]
    edges.extend((v[i] | v[j], v[i ^ j], 0) for i in range(n) for j in range(n))
    targets = sum(v[1:])
    if single_target:
        # Internal vertices have just one producer. Deleting a leaf now
        # blocks the root even when the XOR of all leaves is the zero row.
        layer = v[1:]
        internal = iter(vertices[n:])
        while len(layer) > 1:
            parents = []
            for i in range(1, len(layer), 2):
                parent = next(internal)
                edges.append((layer[i - 1] | layer[i], parent, 0))
                parents.append(parent)
            if len(layer) % 2:
                parents.append(layer[-1])
            layer = parents
        targets = layer[0]
    rng.shuffle(edges)
    return Task(v[0], targets, tuple(edges))


if __name__ == "__main__":
    rng = Random(2026)
    for single in (False, True):
        for d in (1, 2, 3, 4, 6):
            for _ in range(3):
                task = relabelled_xor(d, rng, single_target=single)
                lower, witness = automatic_rank(task)
                assert witness is not None and lower == len(witness) == d
                assert not task.targets & ~task.closure(paid=set(witness))
            print(f"shuffled xor: {single=} {d=} bound={lower} witness_size={len(witness)}")
