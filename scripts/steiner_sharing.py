"""One-shot directed Steiner costs. Vertices are bits in nonnegative Python ints.

Run this file for reproducible examples. No optimizer or cut enumeration is needed.
The exact search is for narrow instances. The projected lower bound never calls it.
"""

from collections import defaultdict, deque
from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from heapq import heappop, heappush
from itertools import chain, combinations, islice
from math import ceil, inf
from operator import or_, xor


def bits(mask):
    """Yield the singleton masks of a finite set."""
    while mask:
        v = mask & -mask
        yield v
        mask ^= v


def insert_row(basis, r):
    """Insert a binary row in place. Report whether the rank increased."""
    while r:
        high = 1 << (r.bit_length() - 1)
        if high not in basis:
            basis[high] = r
            return True
        r ^= basis[high]
    return False


@dataclass(frozen=True)
class Task:
    sources: int
    targets: int
    edges: tuple[tuple[int, int, int], ...]  # (tail mask, head mask, cost)

    def __post_init__(self):
        if min(self.sources, self.targets) < 0 or any(min(e) < 0 for e in self.edges):
            raise ValueError("Masks and costs must be nonnegative")

    def closure(self, *, avoid=0, paid=None):
        """Forward chaining. Skip producers of forbidden vertices or nonfree edges."""
        waiting = defaultdict(list)
        remaining = {}
        reached = self.sources
        for i, (tail, head, price) in enumerate(self.edges):
            if (paid is not None and price and i not in paid) or head & avoid:
                continue
            if not tail:
                reached |= head
            else:
                remaining[i] = tail.bit_count()
                for v in bits(tail):
                    waiting[v].append(i)
        queue = deque(bits(reached))
        while queue:
            for i in waiting[queue.popleft()]:
                remaining[i] -= 1
                if not remaining[i]:
                    head = self.edges[i][1]
                    queue.extend(bits(head & ~reached))
                    reached |= head
        return reached

    def xor_labels(self):
        """Quotient one formal bit per fact by source and free-edge equations.

        The choice of XOR for every free output is heuristic. Extra equations
        can weaken the certificate, but the bound checks the actual rank gains.
        """
        domain = reduce(or_, (t | h for t, h, _ in self.edges), self.sources | self.targets)
        equations = (v ^ t for t, h, c in self.edges if c == 0 for v in bits(h & ~t))
        pivots = {}
        for row in chain(bits(self.sources), equations):
            insert_row(pivots, row)
        labels = {}
        for v in bits(domain):
            if v in pivots:
                labels[v] = reduce(xor, (labels[u] for u in bits(pivots[v] ^ v)), 0)
            else:
                labels[v] = v
        return labels

    def rank_certificate(self, labels=None):
        """Weighted rank bound, and paid edge IDs if a matching solution is verified.

        The lower bound uses dimensions in successive quotients by cheap directions.
        A vector basis alone need not be executable. Verify by forward chaining.
        """
        if self.targets & ~self.closure():
            return inf, None
        if labels is None:
            labels = self.xor_labels()
        if any(v < 0 for v in labels.values()):
            raise ValueError("Labels must be nonnegative binary masks")

        cheap = {}
        for v in bits(self.sources):
            insert_row(cheap, labels[v])
        with_targets = cheap.copy()
        for v in bits(self.targets):
            insert_row(with_targets, labels[v])

        offers = []
        for i, (tail, head, price) in enumerate(self.edges):
            local = cheap.copy()
            for v in bits(tail):
                insert_row(local, labels[v])
            extra = [labels[v] for v in bits(head) if insert_row(local, labels[v])]
            if extra:
                rate = Fraction(price, len(extra))
                offers.extend((rate, i, row) for row in extra)

        total = previous = Fraction(0)
        chosen = set()
        for rate, i, row in sorted(offers):
            deficit = len(with_targets) - len(cheap)
            if deficit == 0:
                break
            total += (rate - previous) * deficit
            previous = rate
            if insert_row(cheap, row) and self.edges[i][2]:
                chosen.add(i)
            insert_row(with_targets, row)
        lower = ceil(total)
        if (sum(self.edges[i][2] for i in chosen) == lower and
                not self.targets & ~self.closure(paid=chosen)):
            return lower, tuple(sorted(chosen))
        return lower, None

    def terminal_cuts(self):
        """Return one sink side per nonfree target. No free edge can enter it.

        For a free producer of a nonfree fact, mark one nonfree input and
        propagate backwards. A marked input blocks crossing the associated cut.
        """
        free = self.closure(paid=set())
        pred = defaultdict(int)
        for tail, head, cost in self.edges:
            if not cost and head & ~free:
                missing = tail & ~free
                for v in bits(head & ~free):
                    pred[v] |= missing & -missing
        for t in bits(self.targets & ~free):
            side = pending = t
            while pending:
                u = pending & -pending
                pending ^= u
                pending |= pred[u] & ~side
                side |= pred[u]
            yield side

    def mandatory_cuts(self):
        """Cut for each fact u whose producer deletion makes a target unreachable."""
        domain = self.closure() & ~self.sources
        for u in bits(domain):
            side = domain & ~self.closure(avoid=u)
            if side & self.targets:
                yield side

    def grouped_bound(self, k=6):
        """Use at most k bits per table, adding mandatory facts after terminal cuts."""
        if k < 1:
            raise ValueError("Expected a positive block size")
        sides = chain(self.terminal_cuts(), self.mandatory_cuts())
        groups = iter(lambda: tuple(islice(sides, k)), ())
        return self.lower_bound(groups)

    def lower_bound(self, groups):
        """Sum saturated pattern bounds. Groups contain small lists of sink sides."""
        if self.targets & ~self.closure():
            return inf
        remaining = [e[2] for e in self.edges]
        lower = 0
        for group in groups:
            cuts = tuple(group)
            if any(c < 0 or c & self.sources or not c & self.targets for c in cuts):
                raise ValueError("Each sink side must miss all sources and hit a target")

            def observe(x):
                return sum(1 << j for j, cut in enumerate(cuts) if x & cut)

            # Edges with the same projected effect use the same Bellman inequality.
            classes = defaultdict(list)
            for i, (tail, head, _) in enumerate(self.edges):
                pre = observe(tail)
                gain = observe(head) & ~pre
                if gain:
                    classes[pre, gain].append(i)
            price = {key: min(remaining[i] for i in ids) for key, ids in classes.items()}
            full = (1 << len(cuts)) - 1
            dist = [inf] * full + [0]
            charge = dict.fromkeys(classes, 0)
            for m in reversed(range(full)):
                moves = {(pre, gain): m | gain for pre, gain in classes
                         if not pre & ~m and gain & ~m}
                dist[m] = min(price[key] + dist[nxt] for key, nxt in moves.items())
                for key, nxt in moves.items():
                    charge[key] = max(charge[key], dist[m] - dist[nxt])
            lower += dist[0]
            for key, ids in classes.items():
                for i in ids:
                    remaining[i] -= charge[key]
        return lower

    def exact(self):
        """Dijkstra on reachable sets. The state count is polynomial at fixed width."""
        best = {self.sources: 0}
        heap = [(0, self.sources)]
        while heap:
            d, state = heappop(heap)
            if d != best[state]:
                continue
            if not self.targets & ~state:
                return d
            for tail, head, price in self.edges:
                if tail & ~state:
                    continue
                nxt = state | head
                if d + price < best.get(nxt, inf):
                    best[nxt] = d + price
                    heappush(heap, (d + price, nxt))
        return inf

    def mandatory_width(self):
        """Width of the quotient order, excluding sources and unreachable facts.

        Each class is represented by its forced facts. Strict inclusion gives
        comparability. A maximum bipartite matching gives a minimum chain cover.
        """
        domain = self.closure() & ~self.sources
        requires = dict.fromkeys(bits(domain), 0)
        for u in requires:
            for v in bits(domain & ~self.closure(avoid=u)):
                requires[v] |= u
        nodes = set(requires.values())
        larger = {a: [b for b in nodes if a != b and not a & ~b] for a in nodes}
        # Alternating paths start on the left. Each right endpoint is visited once.
        paired = {}
        for start in nodes:
            queue = deque([(start, None)])
            previous = {}
            while queue:
                a, parent = queue.popleft()
                for b in larger[a]:
                    if b in previous:
                        continue
                    previous[b] = a, parent
                    if b in paired:
                        queue.append((paired[b], b))
                    else:
                        while b is not None:
                            paired[b], b = previous[b]
                        queue.clear()
                        break
        return len(nodes) - len(paired)


def pair_targets(n, indirect=False):
    """Selecting i covers all pairs containing i, directly or through free copies."""
    pairs = list(combinations(range(n), 2))
    edges = []
    for i in range(n):
        cover = sum(2 << j for j, pair in enumerate(pairs) if i in pair)
        if indirect:
            hub = 2 << (len(pairs) + i)
            edges.append((1, hub, 1))
            edges.extend((hub, t, 0) for t in bits(cover))
        else:
            edges.append((1, cover, 1))
    return Task(1, (2 << len(pairs)) - 2, tuple(edges))


def xor_task(d):
    """All nonzero vectors of F₂^d. Unit-price purchases and free binary sums."""
    vectors = range(1, 1 << d)
    edges = [(1, 1 << i, 1) for i in vectors]
    edges.extend(((1 << i) | (1 << j), 1 << (i ^ j), 0)
                 for i, j in combinations(vectors, 2))
    return Task(1, (1 << (1 << d)) - 2, tuple(edges))


if __name__ == "__main__":
    triangle = Task(1, 14, ((1, 6, 2), (1, 10, 2), (1, 12, 2)))
    # Two independent chains, ending in one conjunctive edge.
    chains = Task(1, 32, ((1, 2, 1), (2, 4, 1), (1, 8, 1), (8, 16, 1), (20, 32, 1)))
    for name, task in [("triangle", triangle), ("pairs", pair_targets(4)),
                       ("via hubs", pair_targets(4, True)), ("two chains", chains)]:
        cuts = list(task.terminal_cuts())
        bound = task.lower_bound([cuts])
        print(f"{name}: target_bits={len(cuts)} target_bound={bound} "
              f"grouped={task.grouped_bound()} rank={task.rank_certificate()[0]} "
              f"optimum={task.exact()} "
              f"width={task.mandatory_width()}")
    for dimension in (2, 3, 5, 8):
        task = xor_task(dimension)
        cut_lp = Fraction((1 << dimension) - 1, 1 << (dimension - 1))
        lower, paid = task.rank_certificate()
        assert paid is not None and lower == dimension
        print(f"xor d={dimension}: edges={len(task.edges)} cut_lp={cut_lp} "
              f"rank={lower} checked_basis_cost={sum(task.edges[i][2] for i in paid)}")
