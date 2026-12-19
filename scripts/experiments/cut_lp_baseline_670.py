#!/usr/bin/env python3
"""Full cut LP as a baseline on the 670-instance random benchmark.

Reproduces exactly the four random datasets of
`hyperpath_bounds.run_experiments(seed=2026)` (general_acyclic 200,
kk_hard 200, cyclic 150, set_cover 120) and evaluates, on each instance:

    OPT (subset DP), LB_chain, full cut LP (all S subset X, T not subset X).

The summary records how often the cut LP alone is exact and lists every
instance where it is not.  Run:

    python3 scripts/experiments/cut_lp_baseline_670.py \
        --out scripts/experiments/cut_lp_baseline_670_results.json
"""

from __future__ import annotations

import argparse
import json
import random
import time

from hyperpath_bounds import (
    exact_opt,
    gen_cyclic,
    gen_general_acyclic,
    gen_kk_hard,
    gen_set_cover,
    lb_chain,
)
from shannon_ceiling import cut_lp


def build_datasets(seed: int = 2026) -> dict:
    rng = random.Random(seed)
    datasets = {}
    datasets["general_acyclic"] = [
        gen_general_acyclic(
            seed + 1000 + i, n=rng.randint(8, 11), m_extra=rng.randint(6, 12)
        )
        for i in range(200)
    ]
    datasets["kk_hard"] = [
        gen_kk_hard(seed + 2000 + i, n=rng.randint(9, 12), m_extra=rng.randint(6, 14))
        for i in range(200)
    ]
    datasets["cyclic"] = [
        gen_cyclic(seed + 3000 + i, n=rng.randint(7, 9), m_extra=rng.randint(5, 10))
        for i in range(150)
    ]
    datasets["set_cover"] = [
        gen_set_cover(seed + 4000 + i, q=rng.randint(4, 6), u=rng.randint(4, 6))
        for i in range(120)
    ]
    return datasets


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", default=None)
    parser.add_argument("--seed", type=int, default=2026)
    args = parser.parse_args()

    datasets = build_datasets(args.seed)
    t0 = time.time()
    eps = 1e-6
    out = {"seed": args.seed, "classes": {}, "gaps": [], "total": {}}
    total = exact_cut = exact_chain = 0
    for cls, hgs in datasets.items():
        n_inst = len(hgs)
        exact_c = exact_l = 0
        opt_sum = 0.0
        for hg in hgs:
            opt = exact_opt(hg)
            lb = lb_chain(hg)
            cut = cut_lp(hg)
            if cut > opt + eps:
                raise AssertionError(
                    f"cut LP {cut} exceeds OPT {opt} on {cls}/{hg.name}"
                )
            if lb > opt + eps:
                raise AssertionError(
                    f"LB_chain {lb} exceeds OPT {opt} on {cls}/{hg.name}"
                )
            opt_sum += opt
            if abs(cut - opt) <= eps:
                exact_c += 1
            if abs(lb - opt) <= eps:
                exact_l += 1
            if cut < opt - eps:
                out["gaps"].append(
                    {
                        "class": cls,
                        "name": hg.name,
                        "n": hg.n,
                        "m": len(hg.edges),
                        "opt": opt,
                        "lb_chain": lb,
                        "cut_lp": cut,
                        "hypergraph": hg.to_json(),
                    }
                )
        out["classes"][cls] = {
            "count": n_inst,
            "avg_opt": opt_sum / n_inst,
            "exact_cut_lp": exact_c,
            "exact_lb_chain": exact_l,
        }
        total += n_inst
        exact_cut += exact_c
        exact_chain += exact_l
        print(
            f"{cls:>16}: {n_inst:3d} instances | cut exact {exact_c:3d}/{n_inst} "
            f"| LB_chain exact {exact_l:3d}/{n_inst} | avg OPT {opt_sum / n_inst:.2f}"
        )
    out["total"] = {
        "count": total,
        "exact_cut_lp": exact_cut,
        "exact_lb_chain": exact_chain,
        "cut_gaps": len(out["gaps"]),
        "time_sec": time.time() - t0,
    }
    print(json.dumps(out["total"], indent=2))
    if args.out:
        with open(args.out, "w") as fh:
            json.dump(out, fh, indent=2)
        print(f"wrote {args.out}")


if __name__ == "__main__":
    main()
