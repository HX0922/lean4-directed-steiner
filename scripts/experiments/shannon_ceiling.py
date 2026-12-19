#!/usr/bin/env python3
"""Polymatroid / Shannon LP ceiling for lower bounds on shortest hyperpaths.

For a directed hypergraph H = (V, E) with source set S and target set T,
consider all normalised monotone submodular functions f : 2^V -> R
(f(empty) = 0, f(X) <= f(Y) for X subset Y,
 f(X) + f(Y) >= f(X | Y) + f(X & Y)) satisfying for every edge e=(A_e,B_e,c_e)

    f(S | A_e | B_e) - f(S | A_e) <= c_e .

For every feasible edge set F one has f(S | T) - f(S) <= cost(F), so

    SHANNON = max_f  f(S | T) - f(S)

is a valid lower bound ("polymatroid certificate ceiling").  It dominates
LB_chain, the full cut LP and every linear rank certificate, because all those
bounds are realised by special submodular functions (or nonnegative sums of
them).  The LP has 2^n variables; local 2-element submodularity inequalities
plus monotonicity are equivalent to global submodularity.

Compared bounds on each instance:
  opt        exact optimum (subset-state Dijkstra)
  lb_chain   L1 chain potential bound
  lp_cut     full cut LP (fractional edge selection)
  lp_cum     repaired cumulative layered LP (LPfix/LPcum)
  rank_heur  linear rank certificate with the simple free-edge XOR labels
             (scripts/steiner_sharing.py)
  shannon    polymatroid / Shannon LP ceiling

Datasets:
  crafted    8 hand-built instances (sharing AND, chains, set-cover triangle,
             XOR families with multiple or single targets, all-unit triangle)
  kk_small   K&K-type natural small instances (n=8..10, acyclic, unit weights,
             |head|=1, |tail|<=2); all six bounds computed
  kk_large_cut_scan  1000 larger K&K-type instances (n=9..14), only OPT,
             LB_chain and cut LP (Shannon LP is too large there)

Usage:
  python3 scripts/experiments/shannon_ceiling.py [--out results.json]
"""

from __future__ import annotations

import argparse
import json
import math
import random
import time
from dataclasses import dataclass
from itertools import combinations

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from hyperpath_bounds import (
    Hypergraph,
    exact_opt,
    lb_chain,
    layered_lp,
    gen_kk_hard,
    INF,
)

try:
    from pathlib import Path
    import sys

    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from steiner_sharing import Task

    def rank_heuristic(hg: Hypergraph) -> int:
        src = sum(1 << s for s in hg.sources)
        tgt = sum(1 << t for t in hg.targets)
        edges = tuple(
            (sum(1 << u for u in tl), sum(1 << v for v in hd), int(w))
            for tl, hd, w in hg.edges
        )
        value, _ = Task(src, tgt, edges).rank_certificate()
        return int(value) if value != INF else None
except Exception:  # pragma: no cover - optional reference column
    def rank_heuristic(hg: Hypergraph):
        return None


# ---------------------------------------------------------------------------
# Shannon / polymatroid LP
# ---------------------------------------------------------------------------

def shannon_lp(hg: Hypergraph, check: bool = True) -> dict:
    """Solve max f(S|T)-f(S) over monotone submodular f with edge constraints."""
    n = hg.n
    N = 1 << n
    src = sum(1 << s for s in hg.sources)
    tgt = sum(1 << t for t in hg.targets)

    # Objective: maximise f(S|T) - f(S).
    c = np.zeros(N)
    c[src | tgt] += 1.0
    c[src] -= 1.0

    rows: list[int] = []
    cols: list[int] = []
    vals: list[float] = []
    rhs: list[float] = []

    def add(entries, b: float) -> None:
        r = len(rhs)
        for col, val in entries:
            if val != 0.0:
                rows.append(r)
                cols.append(col)
                vals.append(float(val))
        rhs.append(float(b))

    # Monotonicity: f(X) - f(X | {i}) <= 0.
    for X in range(N):
        missing = (~X) & (N - 1)
        i = 0
        while missing:
            if missing & 1:
                add([(X, 1.0), (X | (1 << i), -1.0)], 0.0)
            missing >>= 1
            i += 1

    # Local (2-element) submodularity:
    # f(X) + f(X|{i,j}) - f(X|{i}) - f(X|{j}) <= 0 for i<j not in X.
    for X in range(N):
        missing = [i for i in range(n) if not (X >> i) & 1]
        for a in range(len(missing)):
            i = missing[a]
            Xi = X | (1 << i)
            for b in range(a + 1, len(missing)):
                j = missing[b]
                Xj = X | (1 << j)
                Xij = Xi | (1 << j)
                add([(X, 1.0), (Xij, 1.0), (Xi, -1.0), (Xj, -1.0)], 0.0)

    # Edge constraints at the source-augmented tail: f(S|A|B)-f(S|A) <= c_e.
    for tl, hd, w in hg.edges:
        A = 0
        for u in tl:
            A |= 1 << u
        B = 0
        for v in hd:
            B |= 1 << v
        X = src | A
        add([(X | B, 1.0), (X, -1.0)], float(w))

    A_mat = coo_matrix(
        (np.asarray(vals), (np.asarray(rows), np.asarray(cols))),
        shape=(len(rhs), N),
    ).tocsr()
    bounds = [(0.0, 0.0) if X == 0 else (0.0, None) for X in range(N)]

    t0 = time.time()
    res = linprog(-c, A_ub=A_mat, b_ub=np.asarray(rhs), bounds=bounds, method="highs")
    elapsed = time.time() - t0
    if not res.success:
        return {"value": None, "status": res.status, "message": res.message, "time": elapsed}

    f = res.x
    value = float(c @ f)
    out = {
        "value": value,
        "status": int(res.status),
        "time": elapsed,
        "vars": N,
        "constraints": len(rhs),
        "f": f,
    }

    if check:
        # Independent feasibility re-check of the returned function.
        eps = 1e-6
        ok_mono = True
        for X in range(N):
            missing = (~X) & (N - 1)
            i = 0
            while missing:
                if missing & 1 and f[X] > f[X | (1 << i)] + eps:
                    ok_mono = False
                missing >>= 1
                i += 1
        ok_sub = True
        for X in range(N):
            missing = [i for i in range(n) if not (X >> i) & 1]
            for a in range(len(missing)):
                i = missing[a]
                for b in range(a + 1, len(missing)):
                    j = missing[b]
                    lhs = f[X] + f[X | (1 << i) | (1 << j)]
                    rhs_v = f[X | (1 << i)] + f[X | (1 << j)]
                    if lhs > rhs_v + eps:
                        ok_sub = False
        ok_edge = True
        for tl, hd, w in hg.edges:
            A = sum(1 << u for u in tl)
            B = sum(1 << v for v in hd)
            if f[src | A | B] - f[src | A] > float(w) + eps:
                ok_edge = False
        ok_norm = abs(f[0]) <= eps and bool(np.all(f >= -eps))
        out["check"] = {
            "f0_zero": bool(abs(f[0]) <= eps),
            "nonnegative": bool(np.all(f >= -eps)),
            "monotone": bool(ok_mono),
            "submodular_local": bool(ok_sub),
            "edges": bool(ok_edge),
            "objective_matches": bool(abs((f[src | tgt] - f[src]) - value) <= 1e-6),
        }
    return out


# ---------------------------------------------------------------------------
# Full cut LP and other comparison bounds
# ---------------------------------------------------------------------------

def cut_lp(hg: Hypergraph) -> float:
    """min sum c_e x_e over cut constraints; x in [0,1]."""
    n = hg.n
    m = len(hg.edges)
    src = sum(1 << s for s in hg.sources)
    tgt = sum(1 << t for t in hg.targets)
    masks = []
    for tl, hd, _w in hg.edges:
        A = sum(1 << u for u in tl)
        B = sum(1 << v for v in hd)
        masks.append((A, B))
    cuts = [X for X in range(1 << n) if (X & src) == src and (X & tgt) != tgt]
    rows: list[int] = []
    cols: list[int] = []
    vals: list[float] = []
    for r, X in enumerate(cuts):
        for e, (A, B) in enumerate(masks):
            if (A & ~X) == 0 and (B & ~X) != 0:
                rows.append(r)
                cols.append(e)
                vals.append(-1.0)
    A_mat = coo_matrix((vals, (rows, cols)), shape=(len(cuts), m)).tocsr()
    c = np.array([float(w) for _tl, _hd, w in hg.edges])
    res = linprog(
        c,
        A_ub=A_mat,
        b_ub=-np.ones(len(cuts)),
        bounds=[(0.0, 1.0)] * m,
        method="highs",
    )
    if not res.success:
        return INF
    return float(res.fun)


# ---------------------------------------------------------------------------
# Instances
# ---------------------------------------------------------------------------

def xor_family(d: int) -> Hypergraph:
    """F_2^d xor family: source 0, all nonzero vectors are targets, unit purchases."""
    V = 1 << d
    edges = [((0,), (v,), 1) for v in range(1, V)]
    for u, v in combinations(range(1, V), 2):
        edges.append(((u, v), (u ^ v,), 0))
    return Hypergraph(
        n=V,
        sources=[0],
        targets=list(range(1, V)),
        edges=edges,
        name=f"crafted_xor_d{d}",
    )


def xor_single_target(d: int) -> Hypergraph:
    """F_2^d xor family with a free binary AND tree collapsing targets to one."""
    V = 1 << d
    edges = [((0,), (v,), 1) for v in range(1, V)]
    for u, v in combinations(range(1, V), 2):
        edges.append(((u, v), (u ^ v,), 0))
    frontier = list(range(1, V))
    nxt = V
    while len(frontier) > 1:
        a = frontier.pop(0)
        b = frontier.pop(0)
        edges.append(((a, b), (nxt,), 0))
        frontier.append(nxt)
        nxt += 1
    return Hypergraph(
        n=nxt, sources=[0], targets=[nxt - 1], edges=edges, name=f"crafted_xor_single_d{d}"
    )


def crafted_instances() -> list[Hypergraph]:
    return [
        Hypergraph(
            n=5,
            sources=[0],
            targets=[4],
            edges=[((0,), (1,), 1), ((1,), (2,), 1), ((1,), (3,), 1), ((2, 3), (4,), 0)],
            name="crafted_sharing_AND",
        ),
        Hypergraph(
            n=3,
            sources=[0],
            targets=[2],
            edges=[((0,), (1,), 1), ((1,), (2,), 2)],
            name="crafted_chain",
        ),
        Hypergraph(
            n=6,
            sources=[0],
            targets=[5],
            edges=[
                ((0,), (1,), 1),
                ((0,), (2,), 2),
                ((1, 2), (3,), 3),
                ((0,), (4,), 2),
                ((3, 4), (5,), 1),
            ],
            name="crafted_parallel_AND",
        ),
        Hypergraph(
            n=7,
            sources=[0],
            targets=[4, 5, 6],
            edges=[
                ((0,), (1,), 1),
                ((0,), (2,), 1),
                ((0,), (3,), 1),
                ((1,), (4,), 0),
                ((1,), (5,), 0),
                ((2,), (5,), 0),
                ((2,), (6,), 0),
                ((3,), (4,), 0),
                ((3,), (6,), 0),
            ],
            name="crafted_set_cover_triangle",
        ),
        xor_family(2),
        xor_family(3),
        xor_single_target(2),
        # All-unit single-target version of the triangle set-cover reduction:
        # acyclic, |head|=1, |tail|<=2, strictly positive weights, yet the full
        # cut LP has an integrality gap (6.5 < 7).
        Hypergraph(
            n=9,
            sources=[0],
            targets=[8],
            edges=[
                ((0,), (1,), 1),
                ((0,), (2,), 1),
                ((0,), (3,), 1),
                ((1,), (4,), 1),
                ((1,), (5,), 1),
                ((2,), (5,), 1),
                ((2,), (6,), 1),
                ((3,), (4,), 1),
                ((3,), (6,), 1),
                ((4, 5), (7,), 1),
                ((6, 7), (8,), 1),
            ],
            name="crafted_triangle_single_unit",
        ),
    ]


def kk_instances(seed: int, count: int) -> list[Hypergraph]:
    """K&K-type natural small instances: acyclic, unit weights, |head|=1, |tail|<=2."""
    rng = random.Random(seed)
    out = []
    for i in range(count):
        n = rng.choice([8, 9, 10])
        m_extra = rng.randint(6, 12)
        hg = gen_kk_hard(seed + 5000 + i, n=n, m_extra=m_extra)
        hg.name = f"kk_small_{i}_n{n}_m{len(hg.edges)}"
        out.append(hg)
    return out


def kk_large_instances(seed: int, count: int) -> list[Hypergraph]:
    """Larger K&K-type instances used only for the cut-LP-vs-OPT scan."""
    rng = random.Random(seed + 17)
    out = []
    for i in range(count):
        n = rng.randint(9, 14)
        m_extra = rng.randint(5, 22)
        hg = gen_kk_hard(seed + 9000 + i, n=n, m_extra=m_extra)
        hg.name = f"kk_large_{i}_n{n}_m{len(hg.edges)}"
        out.append(hg)
    return out


def evaluate_instance(hg: Hypergraph, want_f: bool = False) -> dict:
    t0 = time.time()
    opt = exact_opt(hg)
    lb = lb_chain(hg)
    lp_cut = cut_lp(hg)
    lp_cum = layered_lp(hg, fix_mode="cumulative")
    rank = rank_heuristic(hg)
    sh = shannon_lp(hg)
    elapsed = time.time() - t0
    row = {
        "name": hg.name,
        "n": hg.n,
        "m": len(hg.edges),
        "opt": opt,
        "lb_chain": lb,
        "lp_cut": lp_cut,
        "lp_cum": lp_cum,
        "rank_heur": rank,
        "shannon": sh["value"],
        "shannon_status": sh.get("status"),
        "shannon_time": sh.get("time"),
        "shannon_vars": sh.get("vars"),
        "shannon_constraints": sh.get("constraints"),
        "check": sh.get("check"),
        "time": elapsed,
        "hypergraph": hg.to_json(),
    }
    if want_f and "f" in sh:
        row["shannon_f"] = [float(v) for v in sh["f"]]
    return row


def evaluate_cut_only(hg: Hypergraph) -> dict:
    opt = exact_opt(hg)
    lb = lb_chain(hg)
    lp_cut = cut_lp(hg)
    return {
        "name": hg.name,
        "n": hg.n,
        "m": len(hg.edges),
        "opt": opt,
        "lb_chain": lb,
        "lp_cut": lp_cut,
    }


def validate(rows: list[dict]) -> dict:
    eps = 1e-6
    issues = []
    for r in rows:
        s = r["shannon"]
        if s is None:
            issues.append(f"{r['name']}: shannon LP not solved ({r['shannon_status']})")
            continue
        if s > r["opt"] + eps:
            issues.append(f"{r['name']}: shannon {s} > opt {r['opt']}")
        if s < r["lb_chain"] - eps:
            issues.append(f"{r['name']}: shannon {s} < lb_chain {r['lb_chain']}")
        if s < r["lp_cut"] - eps:
            issues.append(f"{r['name']}: shannon {s} < lp_cut {r['lp_cut']}")
        if r["lb_chain"] > r["opt"] + eps:
            issues.append(f"{r['name']}: lb_chain {r['lb_chain']} > opt {r['opt']}")
        if r["lp_cut"] > r["opt"] + eps:
            issues.append(f"{r['name']}: lp_cut {r['lp_cut']} > opt {r['opt']}")
        if r["lp_cum"] > r["opt"] + eps:
            issues.append(f"{r['name']}: lp_cum {r['lp_cum']} > opt {r['opt']}")
        ck = r.get("check") or {}
        if ck and not all(ck.values()):
            issues.append(f"{r['name']}: certificate check failed {ck}")
        rh = r.get("rank_heur")
        if rh is not None and rh > s + 1.0 + eps:
            issues.append(f"{r['name']}: rank_heur {rh} > shannon {s} + 1")
    return {"issues": issues, "count": len(issues)}


def validate_scan(rows: list[dict]) -> dict:
    eps = 1e-6
    issues = []
    for r in rows:
        if r["lp_cut"] > r["opt"] + eps:
            issues.append(f"{r['name']}: lp_cut {r['lp_cut']} > opt {r['opt']}")
        if r["lb_chain"] > r["opt"] + eps:
            issues.append(f"{r['name']}: lb_chain {r['lb_chain']} > opt {r['opt']}")
    return {"issues": issues, "count": len(issues)}


def summarize(rows: list[dict], label: str) -> dict:
    def ratios(key):
        return [min(r[key] / r["opt"], 1e9) if r["opt"] > 0 else 1.0 for r in rows]

    def exact_count(key):
        return sum(1 for r in rows if r[key] is not None and abs(r[key] - r["opt"]) <= 1e-6)

    ratios_chain = ratios("lb_chain")
    ratios_cut = ratios("lp_cut")
    ratios_cum = ratios("lp_cum")
    ratios_sh = ratios("shannon")
    diffs = [r["shannon"] - r["lb_chain"] for r in rows if r["shannon"] is not None]
    cut_diffs = [r["shannon"] - r["lp_cut"] for r in rows if r["shannon"] is not None]
    return {
        "label": label,
        "count": len(rows),
        "avg_opt": sum(r["opt"] for r in rows) / len(rows),
        "avg_lb_chain": sum(ratios_chain) / len(rows),
        "exact_lb_chain": exact_count("lb_chain"),
        "avg_lp_cut": sum(ratios_cut) / len(rows),
        "exact_lp_cut": exact_count("lp_cut"),
        "avg_lp_cum": sum(ratios_cum) / len(rows),
        "exact_lp_cum": exact_count("lp_cum"),
        "avg_shannon": sum(ratios_sh) / len(rows),
        "exact_shannon": exact_count("shannon"),
        "shannon_gt_chain": sum(1 for d in diffs if d > 1e-6),
        "shannon_eq_chain": sum(1 for d in diffs if abs(d) <= 1e-6),
        "shannon_lt_chain": sum(1 for d in diffs if d < -1e-6),
        "max_shannon_minus_chain": max(diffs) if diffs else None,
        "avg_shannon_minus_chain": sum(diffs) / len(diffs) if diffs else None,
        "shannon_gt_cut": sum(1 for d in cut_diffs if d > 1e-6),
        "shannon_eq_cut": sum(1 for d in cut_diffs if abs(d) <= 1e-6),
        "shannon_lt_cut": sum(1 for d in cut_diffs if d < -1e-6),
        "max_shannon_minus_cut": max(cut_diffs) if cut_diffs else None,
        "avg_shannon_time": sum(r["shannon_time"] or 0 for r in rows) / len(rows),
        "max_shannon_time": max((r["shannon_time"] or 0) for r in rows),
    }


def summarize_scan(rows: list[dict], label: str) -> dict:
    eps = 1e-6
    return {
        "label": label,
        "count": len(rows),
        "n_min": min(r["n"] for r in rows),
        "n_max": max(r["n"] for r in rows),
        "opt_sum": sum(r["opt"] for r in rows),
        "avg_opt": sum(r["opt"] for r in rows) / len(rows),
        "exact_lb_chain": sum(1 for r in rows if abs(r["lb_chain"] - r["opt"]) <= eps),
        "exact_lp_cut": sum(1 for r in rows if abs(r["lp_cut"] - r["opt"]) <= eps),
        "cut_lt_opt": sum(1 for r in rows if r["lp_cut"] < r["opt"] - eps),
        "cut_lt_chain": sum(1 for r in rows if r["lp_cut"] < r["lb_chain"] - eps),
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", default=None)
    parser.add_argument("--seed", type=int, default=2026)
    parser.add_argument("--kk-count", type=int, default=80)
    parser.add_argument("--scan-count", type=int, default=1000)
    args = parser.parse_args()

    result = {"seed": args.seed, "datasets": {}, "summaries": {}, "validation": {}}

    crafted = crafted_instances()
    kk = kk_instances(args.seed, args.kk_count)
    for label, dataset in [("crafted", crafted), ("kk_small", kk)]:
        rows = [evaluate_instance(hg, want_f=(label == "crafted")) for hg in dataset]
        result["datasets"][label] = rows
        result["summaries"][label] = summarize(rows, label)
        result["validation"][label] = validate(rows)

    scan_hgs = kk_large_instances(args.seed, args.scan_count)
    scan_rows = [evaluate_cut_only(hg) for hg in scan_hgs]
    result["summaries"]["kk_large_cut_scan"] = summarize_scan(scan_rows, "kk_large_cut_scan")
    result["validation"]["kk_large_cut_scan"] = validate_scan(scan_rows)
    result["kk_large_cut_scan_gap_examples"] = [
        r for r in scan_rows if r["lp_cut"] < r["opt"] - 1e-6
    ][:10]

    if args.out:
        with open(args.out, "w") as fh:
            json.dump(result, fh, indent=2)
        print(f"wrote {args.out}")

    for label in ("crafted", "kk_small"):
        rows = result["datasets"][label]
        print(f"\n== {label} ==")
        for r in rows if label == "crafted" else rows[:16]:
            print(
                f"{r['name']:>30} n={r['n']:2d} m={r['m']:2d} "
                f"opt={r['opt']:5.2f} chain={r['lb_chain']:5.2f} "
                f"cut={r['lp_cut']:5.2f} cum={r['lp_cum']:5.2f} "
                f"rank={r['rank_heur']} shannon={r['shannon']:7.3f} "
                f"t={r['shannon_time']:.2f}s"
            )
        s = result["summaries"][label]
        print(json.dumps(s, indent=2))
        print("issues:", result["validation"][label]["issues"])
    print("\n== kk_large_cut_scan ==")
    print(json.dumps(result["summaries"]["kk_large_cut_scan"], indent=2))
    print("issues:", result["validation"]["kk_large_cut_scan"]["issues"])
    print("gap examples:", result["kk_large_cut_scan_gap_examples"])


if __name__ == "__main__":
    main()
