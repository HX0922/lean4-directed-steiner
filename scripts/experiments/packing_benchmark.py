"""Reproduce the sparse-packing experiments with the archived cut LP baselines.

From the repo root, run python3 -m scripts.experiments.packing_benchmark
with NumPy and SciPy installed (imported by the existing benchmark generators).
"""

from fractions import Fraction
from math import ceil, inf
from random import Random
from statistics import mean, median

from scripts.experiments.automatic_rank import automatic_rank, combined, distances, mandatory_price
from scripts.experiments.cut_packing import (
    ascent, check, packing_solution, simultaneous, solve, thresholds,
)
from scripts.experiments.hyperpath_bounds import (
    gen_cyclic, gen_general_acyclic, gen_kk_hard, gen_set_cover,
)
from scripts.steiner_sharing import Task


def convert(hg):
    def mask(vs):
        return sum(1 << i for i in set(vs))
    return Task(mask(hg.sources), mask(hg.targets),
                tuple((mask(t), mask(h), w) for t, h, w in hg.edges))


def cohorts():
    # Same seed, size ranges and call order as hyperpath_bounds.run_experiments.
    rng = Random(2026)
    for name, make, offset, n, sizes in [
        ("acyclic", gen_general_acyclic, 1000, 200, (8, 11, 6, 12)),
        ("unit", gen_kk_hard, 2000, 200, (9, 12, 6, 14)),
        ("cyclic", gen_cyclic, 3000, 150, (7, 9, 5, 10)),
        ("cover", gen_set_cover, 4000, 120, (4, 6, 4, 6)),
    ]:
        lo, hi, a, b = sizes
        yield name, [convert(make(2026 + offset + i, rng.randint(lo, hi), rng.randint(a, b)))
                     for i in range(n)]
    # shannon_ceiling.kk_large_instances, seed 2026.
    rng = Random(2026 + 17)
    yield "large", [convert(gen_kk_hard(2026 + 9000 + i, rng.randint(9, 14),
                                       rng.randint(5, 22))) for i in range(1000)]


def verify(task, result, opt):
    lower, witness = result
    assert lower <= opt
    if witness is not None:
        assert not task.targets & ~task.closure(paid=set(witness))
        assert sum(task.edges[j][2] for j in witness) == opt == ceil(lower)


def evaluate(task, name, index):
    dist = distances(task, [w for _, _, w in task.edges])
    chain = thresholds(task, dist)
    nested = ascent(task, dist, nested=True)
    restarts = [ascent(task, dist, rule) for rule in ("far", "near", "first")]
    parallel = simultaneous(task)
    packs = [chain, *restarts, parallel]
    packed, witness = packing_solution(task, packs)
    dual = sum(packed.values())
    rank, wr = automatic_rank(task)
    price, wp = mandatory_price(task)

    # No exact information is used above. The only fractional entries in the
    # archived 670 + 1000 baselines are zero-based cover rows 60, 86 and 111
    # (cut_lp_baseline_670_results.json and shannon_ceiling_results.json).
    opt = task.exact()
    assert 0 < opt < inf
    gap = name == "cover" and index in (60, 86, 111)
    lp = Fraction(3, 2) if gap else opt
    assert not gap or opt == 2
    for result in [(dual, witness), (price, wp), (rank, wr)]:
        verify(task, result, opt)
    values = [check(task, p)[0] for p in (chain, nested, *restarts, parallel)]
    assert values[1] <= values[0] <= dual <= lp
    assert dual == max(values)
    if gap:
        print(f"cover[{index}]: lp={lp} packed={dual} rank={rank} price={price} "
              f"witness={witness}")
    return {
        "opt": opt, "lp": lp, "chain": values[0], "nested": values[1],
        "far": values[2], "near": values[3], "first": values[4],
        "parallel": values[5], "dual": dual,
        "rank_price_chain": max(rank, price, values[0]),
        "witness_rp": wr is not None or wp is not None,
        "witness_dual": witness is not None,
        "witness_any": any(w is not None for w in (wr, wp, witness)),
    }


def report(name, rows):
    print(f"{name}: n={len(rows)} opt_sum={sum(r['opt'] for r in rows)} "
          f"lp_exact={sum(r['lp'] == r['opt'] for r in rows)}")
    for key in ("chain", "nested", "far", "near", "first", "parallel", "dual",
                "rank_price_chain"):
        ratios = sorted(float(r[key] / r["lp"]) for r in rows)
        print(f" {key:>16}   mean={mean(ratios):.4f}   min={min(ratios):.4f} "
              f"  p10={ratios[(len(rows)-1)//10]:.4f}   median={median(ratios):.4f} "
              f"  match_lp={ratios.count(1)}   above_lp={sum(x > 1 for x in ratios)} "
              f"  match_opt={sum(r[key] == r['opt'] for r in rows)}")
    print(" ", {key: sum(r[key] for r in rows)
                 for key in ("witness_rp", "witness_dual", "witness_any")},
          "rounded_exact", sum(ceil(r["dual"]) == r["opt"] for r in rows))


def fuzz():
    rng = Random(6301)
    for _ in range(1000):
        masks = 1 << rng.randint(1, 7)
        task = Task(rng.randrange(masks), rng.randrange(masks),
                    tuple((rng.randrange(masks), rng.randrange(masks), rng.randrange(6))
                          for _ in range(rng.randrange(11))))
        opt = task.exact()
        for solver in [automatic_rank, mandatory_price, combined, solve]:
            verify(task, solver(task), opt)
    print("fuzz: 1000 passed")


if __name__ == "__main__":
    fuzz()
    small = []
    # Cross-check generator alignment before using the archived LP comparisons.
    reference = {"acyclic": (1978, 162), "unit": (586, 155), "cyclic": (3492, 143),
                 "cover": (274, 10), "large": (2854, 805)}
    for name, tasks in cohorts():
        rows = [evaluate(task, name, i) for i, task in enumerate(tasks)]
        assert (sum(r["opt"] for r in rows),
                sum(r["chain"] == r["opt"] for r in rows)) == reference[name]
        report(name, rows)
        if name != "large":
            small.extend(rows)
    report("all small", small)
