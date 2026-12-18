#!/usr/bin/env python3
"""Numerical screening of lower/upper bounds for shortest hyperpaths.

Model (Krieger & Kececioglu 2023, "Shortest Hyperpaths"):
  - directed hypergraph H = (V, E), each hyperedge e = (tail(e), head(e), w_e),
    w_e >= 0; a set F of hyperedges reaches t from sources S if starting from S
    and repeatedly firing e with tail(e) reached (paying w_e once), t becomes
    reached.
  - OPT = min_{F reaching all targets T} sum_{e in F} w_e.

Bounds compared:
  - lb_chain : D_max(v) = min_{e: v in head(e)} (w_e + max_{u in tail(e)} D_max(u)),
               D_max(s)=0; LB = max_{t in T} D_max(t).  (lower bound)
  - d_sum    : Knuth additive DP D_sum(v) = min_e (w_e + sum_{u in tail(e)} D_sum(u)).
               For single target OPT <= D_sum(t).  For multiple targets we use the
               valid union upper bound sum_{t in T} D_sum(t) (cost of union of
               derivation trees <= sum of their costs).
  - layered_lp: time-expanded LP from the Opus proposal:
               z_{v,0} = [v in S]
               z_{v,i} <= z_{v,i-1} + sum_{e: v in head(e)} y_{e,i}
               y_{e,i} <= z_{u,i-1}              (u in tail(e))
               sum_{i=1..n} y_{e,i} <= x_e
               z_{t,n} >= 1 (t in T), min sum_e w_e x_e, variables in [0,1].
  - exact_opt: exact subset-state DP over reached vertex sets (2^n states).
               Cross-checked against brute-force enumeration on tiny instances.

Usage:
  python3 scripts/experiments/hyperpath_bounds.py [--out results.json] [--seed 2026]
"""

from __future__ import annotations

import argparse
import json
import math
import random
import statistics
import time
from dataclasses import dataclass, asdict
from typing import Iterable

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

INF = float("inf")


@dataclass
class Hypergraph:
    n: int
    sources: list[int]
    targets: list[int]
    edges: list[tuple[tuple[int, ...], tuple[int, ...], float]]
    name: str = ""

    def to_json(self) -> dict:
        return {
            "name": self.name,
            "n": self.n,
            "sources": self.sources,
            "targets": self.targets,
            "edges": [
                {"tail": list(t), "head": list(h), "w": w}
                for (t, h, w) in self.edges
            ],
        }


# ---------------------------------------------------------------------------
# Exact OPT
# ---------------------------------------------------------------------------

def exact_opt(hg: Hypergraph) -> float:
    """Exact OPT via subset-state DP.  State = set of already reached vertices.

    Transitions only add vertices, so masks increase numerically; a single pass
    over masks in increasing order suffices.
    """
    n = hg.n
    src = 0
    for s in hg.sources:
        src |= 1 << s
    tgt = 0
    for t in hg.targets:
        tgt |= 1 << t

    tails = []
    heads = []
    weights = []
    for tl, hd, w in hg.edges:
        tm = 0
        for u in tl:
            tm |= 1 << u
        hm = 0
        for v in hd:
            hm |= 1 << v
        tails.append(tm)
        heads.append(hm)
        weights.append(float(w))

    m = len(hg.edges)
    dp = [INF] * (1 << n)
    dp[src] = 0.0
    full = (1 << n) - 1
    for mask in range(1 << n):
        cur = dp[mask]
        if cur == INF:
            continue
        notmask = full ^ mask
        for j in range(m):
            tm = tails[j]
            if tm & notmask:
                continue  # some tail vertex not yet reached
            hm = heads[j]
            newbits = hm & notmask
            if not newbits:
                continue  # firing adds nothing
            nm = mask | hm
            nd = cur + weights[j]
            if nd < dp[nm]:
                dp[nm] = nd
    return min(dp[mask] for mask in range(1 << n) if (mask & tgt) == tgt)


def brute_force_opt(hg: Hypergraph) -> float:
    """Exhaustive enumeration over edge subsets (only for validation)."""
    m = len(hg.edges)
    src_mask = 0
    for s in hg.sources:
        src_mask |= 1 << s
    best = INF

    def reaches(mask_edges: int) -> bool:
        reached = src_mask
        changed = True
        while changed:
            changed = False
            for j, (tl, hd, _w) in enumerate(hg.edges):
                if not (mask_edges >> j) & 1:
                    continue
                ok = True
                for u in tl:
                    if not (reached >> u) & 1:
                        ok = False
                        break
                if not ok:
                    continue
                for v in hd:
                    if not (reached >> v) & 1:
                        reached |= 1 << v
                        changed = True
        for t in hg.targets:
            if not (reached >> t) & 1:
                return False
        return True

    for sub in range(1 << m):
        cost = 0.0
        for j in range(m):
            if (sub >> j) & 1:
                cost += hg.edges[j][2]
        if cost >= best:
            continue
        if reaches(sub):
            best = cost
    return best


# ---------------------------------------------------------------------------
# Lower bound LB_chain
# ---------------------------------------------------------------------------

def lb_chain(hg: Hypergraph, return_dist: bool = False):
    n = hg.n
    D = [INF] * n
    for s in hg.sources:
        D[s] = 0.0
    for _ in range(n + 1):
        changed = False
        for tl, hd, w in hg.edges:
            mx = max(D[u] for u in tl)
            if mx == INF:
                continue
            cand = mx + w
            for v in hd:
                if cand < D[v] - 1e-12:
                    D[v] = cand
                    changed = True
        if not changed:
            break
    lb = max(D[t] for t in hg.targets)
    return (lb, D) if return_dist else lb


# ---------------------------------------------------------------------------
# Upper bound D_sum (Knuth additive DP)
# ---------------------------------------------------------------------------

def d_sum_dist(hg: Hypergraph) -> list[float]:
    n = hg.n
    dist = [INF] * n
    for s in hg.sources:
        dist[s] = 0.0
    settled = [False] * n
    for _ in range(n):
        v = None
        best = INF
        for u in range(n):
            if not settled[u] and dist[u] < best:
                best = dist[u]
                v = u
        if v is None or best == INF:
            break
        settled[v] = True
        for tl, hd, w in hg.edges:
            if v not in tl:
                continue
            if not all(settled[u] for u in tl):
                continue
            cand = w + sum(dist[u] for u in tl)
            for h in hd:
                if not settled[h] and cand < dist[h]:
                    dist[h] = cand
    return dist


def d_sum_upper(hg: Hypergraph) -> float:
    """Valid upper bound for reaching ALL targets: sum of per-target tree costs."""
    dist = d_sum_dist(hg)
    if any(dist[t] == INF for t in hg.targets):
        return INF
    return sum(dist[t] for t in hg.targets)


# ---------------------------------------------------------------------------
# Layered LP
# ---------------------------------------------------------------------------

def layered_lp(hg: Hypergraph, return_solution: bool = False, fix_mode: str = "none"):
    n = hg.n
    m = len(hg.edges)
    n_layers = n  # layers 1..n; layer 0 is initial sources

    nz = n * (n_layers + 1)          # z[i,v] = i*n + v, i=0..n
    ny = n_layers * m                # y[i-1,e] = nz + (i-1)*m + e, i=1..n
    nx0 = nz + ny
    num_vars = nx0 + m

    def zidx(i: int, v: int) -> int:
        return i * n + v

    def yidx(i: int, e: int) -> int:
        return nz + (i - 1) * m + e

    def xidx(e: int) -> int:
        return nx0 + e

    c = np.zeros(num_vars, dtype=float)
    for e, (_tl, _hd, w) in enumerate(hg.edges):
        c[xidx(e)] = float(w)

    rows: list[int] = []
    cols: list[int] = []
    vals: list[float] = []
    rhs: list[float] = []

    def add_row(entries: Iterable[tuple[int, float]], b: float) -> None:
        r = len(rhs)
        for col, val in entries:
            if val != 0.0:
                rows.append(r)
                cols.append(col)
                vals.append(float(val))
        rhs.append(float(b))

    in_edges: list[list[int]] = [[] for _ in range(n)]
    for e, (_tl, hd, _w) in enumerate(hg.edges):
        for v in hd:
            in_edges[v].append(e)

    # z_{v,i} - z_{v,i-1} - sum_{e: v in head(e)} y_{e,i} <= 0
    for i in range(1, n_layers + 1):
        for v in range(n):
            entries = [(zidx(i, v), 1.0), (zidx(i - 1, v), -1.0)]
            for e in in_edges[v]:
                entries.append((yidx(i, e), -1.0))
            add_row(entries, 0.0)

    # y_{e,i} - z_{u,i-1} <= 0 for each u in tail(e)
    for e, (tl, _hd, _w) in enumerate(hg.edges):
        for i in range(1, n_layers + 1):
            for u in tl:
                add_row([(yidx(i, e), 1.0), (zidx(i - 1, u), -1.0)], 0.0)

    # sum_i y_{e,i} - x_e <= 0
    for e in range(m):
        entries = [(yidx(i, e), 1.0) for i in range(1, n_layers + 1)]
        entries.append((xidx(e), -1.0))
        add_row(entries, 0.0)

    # Optional repairs of the "fractional persistence" loophole.
    # final:      sum_{i=1..n} y_{e,i} <= z_{u,n}     for u in tail(e)
    # cumulative: sum_{j=1..i} y_{e,j} <= z_{u,i-1}   for u in tail(e), i=1..n
    # Both are valid for integral schedules: firing e at some layer t<=i
    # implies every tail u is reached by layer t-1 <= i-1, and reachability is
    # monotone.  The cumulative family dominates the final one.
    if fix_mode == "final":
        for e, (tl, _hd, _w) in enumerate(hg.edges):
            for u in tl:
                entries = [(yidx(i, e), 1.0) for i in range(1, n_layers + 1)]
                entries.append((zidx(n_layers, u), -1.0))
                add_row(entries, 0.0)
    elif fix_mode == "cumulative":
        for e, (tl, _hd, _w) in enumerate(hg.edges):
            for u in tl:
                for i in range(1, n_layers + 1):
                    entries = [(yidx(j, e), 1.0) for j in range(1, i + 1)]
                    entries.append((zidx(i - 1, u), -1.0))
                    add_row(entries, 0.0)

    # z_{t,n} >= 1  <->  -z_{t,n} <= -1
    for t in hg.targets:
        add_row([(zidx(n_layers, t), -1.0)], -1.0)

    A = coo_matrix(
        (np.asarray(vals), (np.asarray(rows), np.asarray(cols))),
        shape=(len(rhs), num_vars),
    ).tocsr()
    b = np.asarray(rhs)

    bounds: list[tuple[float, float]] = []
    src_set = set(hg.sources)
    # layer 0 z fixed
    for v in range(n):
        bounds.append((1.0, 1.0) if v in src_set else (0.0, 0.0))
    # layers 1..n z in [0,1]
    for _ in range(n_layers * n):
        bounds.append((0.0, 1.0))
    # y in [0,1]
    for _ in range(n_layers * m):
        bounds.append((0.0, 1.0))
    # x in [0,1]
    for _ in range(m):
        bounds.append((0.0, 1.0))

    res = linprog(c, A_ub=A, b_ub=b, bounds=bounds, method="highs")
    if not res.success:
        if return_solution:
            return INF, None
        return INF
    if return_solution:
        return float(res.fun), res.x
    return float(res.fun)


# ---------------------------------------------------------------------------
# Instance generators
# ---------------------------------------------------------------------------

def _base_acyclic_edges(n: int, rng: random.Random, general: bool = True):
    """Edges guaranteeing every vertex 1..n-1 is reachable from 0."""
    edges = []
    for h in range(1, n):
        choices = list(range(h))
        k = rng.choice([1, 2]) if len(choices) >= 2 else 1
        if not general:
            k = rng.choice([1, 2]) if len(choices) >= 2 else 1
        tl = tuple(sorted(rng.sample(choices, k)))
        hd = (h,)
        w = rng.randint(1, 10) if general else 1
        edges.append((tl, hd, w))
    return edges


def gen_general_acyclic(seed: int, n: int = 9, m_extra: int = 10) -> Hypergraph:
    rng = random.Random(seed)
    edges = _base_acyclic_edges(n, rng, general=True)
    for _ in range(m_extra):
        h = rng.randint(1, n - 1)
        maxk = min(3, h)
        k = rng.randint(1, maxk)
        tl = tuple(sorted(rng.sample(range(h), k)))
        # heads all > max(tl), preserve acyclicity
        lo = max(tl) + 1
        max_heads = min(2, n - lo)
        r = rng.randint(1, max_heads)
        hd = tuple(sorted(rng.sample(range(lo, n), r)))
        w = rng.randint(1, 10)
        edges.append((tl, hd, w))
    return Hypergraph(n=n, sources=[0], targets=[n - 1], edges=edges, name="general_acyclic")


def gen_kk_hard(seed: int, n: int = 11, m_extra: int = 10) -> Hypergraph:
    """Acyclic, unit weights, |head|=1, |tail|<=2 (K&K NP-complete regime)."""
    rng = random.Random(seed)
    edges = []
    # base reachability edges, |head|=1, |tail|<=2, unit weight
    for h in range(1, n):
        choices = list(range(h))
        k = rng.choice([1, 2]) if len(choices) >= 2 else 1
        tl = tuple(sorted(rng.sample(choices, k)))
        edges.append((tl, (h,), 1))
    for _ in range(m_extra):
        h = rng.randint(2, n - 1)
        choices = list(range(h))
        k = rng.choice([1, 2])
        tl = tuple(sorted(rng.sample(choices, k)))
        edges.append((tl, (h,), 1))
    return Hypergraph(n=n, sources=[0], targets=[n - 1], edges=edges, name="kk_hard")


def gen_cyclic(seed: int, n: int = 8, m_extra: int = 8) -> Hypergraph:
    rng = random.Random(seed)
    edges = []
    # base directed path 0 -> 1 -> ... -> n-1 guarantees feasibility
    for h in range(1, n):
        edges.append(((h - 1,), (h,), rng.randint(1, 10)))
    for _ in range(m_extra):
        p = rng.random()
        if p < 0.45:
            k = rng.choice([1, 2])
        elif p < 0.8:
            k = 2
        else:
            k = 3
        k = min(k, n - 1)
        tl = tuple(sorted(rng.sample(range(n), k)))
        # head not in tail, single or double
        avail = [v for v in range(n) if v not in tl]
        if not avail:
            continue
        r = 1 if rng.random() < 0.75 else min(2, len(avail))
        hd = tuple(sorted(rng.sample(avail, r)))
        w = rng.randint(1, 10)
        edges.append((tl, hd, w))
    return Hypergraph(n=n, sources=[0], targets=[n - 1], edges=edges, name="cyclic")


def gen_set_cover(seed: int, q: int = 5, u: int = 6) -> Hypergraph:
    """Set-cover instance: s -> set_i (cost 1) -> element_j (cost 0).

    Targets = all element vertices (multi-target).  |head|=1, |tail|=1.
    """
    rng = random.Random(seed)
    # incidence ensuring every element covered at least once
    sets: list[set[int]] = []
    for _ in range(q):
        sets.append(set())
    for j in range(u):
        i = rng.randrange(q)
        sets[i].add(j)
    for i in range(q):
        # random extras
        for j in range(u):
            if rng.random() < 0.25:
                sets[i].add(j)
    # ensure no empty set maybe fine; keep all
    n = 1 + q + u
    edges = []
    for i in range(q):
        set_node = 1 + i
        edges.append(((0,), (set_node,), 1))
        for j in sorted(sets[i]):
            elem_node = 1 + q + j
            edges.append(((set_node,), (elem_node,), 0))
    targets = [1 + q + j for j in range(u)]
    return Hypergraph(n=n, sources=[0], targets=targets, edges=edges, name="set_cover")


# ---------------------------------------------------------------------------
# Evaluation / reporting
# ---------------------------------------------------------------------------

def evaluate(hg: Hypergraph, check_bruteforce: bool = False) -> dict:
    t0 = time.time()
    opt = exact_opt(hg)
    if check_bruteforce:
        bf = brute_force_opt(hg)
        if abs(bf - opt) > 1e-9:
            raise AssertionError(f"exact_opt {opt} != brute_force {bf} on {hg.name}")
    lb = lb_chain(hg)
    lp = layered_lp(hg)
    lp_fix = layered_lp(hg, fix_mode="final")
    lp_cum = layered_lp(hg, fix_mode="cumulative")
    dsu = d_sum_upper(hg)
    dt = time.time() - t0
    return {
        "name": hg.name,
        "n": hg.n,
        "m": len(hg.edges),
        "k_targets": len(hg.targets),
        "opt": opt,
        "lb_chain": lb,
        "layered_lp": lp,
        "layered_lp_fixed": lp_fix,
        "layered_lp_cumulative": lp_cum,
        "best_lower": max(lb, lp_fix, lp_cum),
        "d_sum_upper": dsu,
        "time": dt,
        "hypergraph": hg.to_json(),
    }


def check_bounds(rows: list[dict]) -> dict:
    """Sanity checks and diagnostics (counts + small samples)."""
    eps = 1e-6
    lists = {
        "lb_gt_opt": [], "lp_gt_opt": [], "dsum_lt_opt": [],
        "lp_lt_lb": [], "lpfix_gt_opt": [], "lpfix_lt_lb": [],
        "lpcum_gt_opt": [], "lpcum_lt_lb": [],
    }
    for r in rows:
        if r["lb_chain"] > r["opt"] + eps:
            lists["lb_gt_opt"].append(r["name"])
        if r["layered_lp"] > r["opt"] + eps:
            lists["lp_gt_opt"].append(r["name"])
        if r["d_sum_upper"] < r["opt"] - eps:
            lists["dsum_lt_opt"].append(r["name"])
        if r["layered_lp"] < r["lb_chain"] - eps:
            lists["lp_lt_lb"].append(r["name"])
        if r["layered_lp_fixed"] > r["opt"] + eps:
            lists["lpfix_gt_opt"].append(r["name"])
        if r["layered_lp_fixed"] < r["lb_chain"] - eps:
            lists["lpfix_lt_lb"].append(r["name"])
        if r["layered_lp_cumulative"] > r["opt"] + eps:
            lists["lpcum_gt_opt"].append(r["name"])
        if r["layered_lp_cumulative"] < r["lb_chain"] - eps:
            lists["lpcum_lt_lb"].append(r["name"])
    return {k: {"count": len(v), "sample": v[:3]} for k, v in lists.items()}


def summarize(rows: list[dict], label: str) -> dict:
    def ratios(key):
        return [min(r[key] / r["opt"], 1e9) if r["opt"] > 0 else 1.0 for r in rows]

    lb = ratios("lb_chain")
    lp = ratios("layered_lp")
    lpf = ratios("layered_lp_fixed")
    lpc = ratios("layered_lp_cumulative")
    ds = ratios("d_sum_upper")
    opt = [r["opt"] for r in rows]
    n = len(rows)
    eps = 1e-6

    def avg(x):
        return sum(x) / len(x)

    def pct(cond):
        return 100.0 * sum(1 for r in rows if cond(r)) / n

    improved_lp_over_lb = [
        (r["layered_lp"] - r["lb_chain"]) / r["opt"] if r["opt"] > 0 else 0.0
        for r in rows
    ]
    improved_lpf_over_lb = [
        (r["layered_lp_fixed"] - r["lb_chain"]) / r["opt"] if r["opt"] > 0 else 0.0
        for r in rows
    ]
    improved_lpf_over_lp = [
        (r["layered_lp_fixed"] - r["layered_lp"]) / r["opt"] if r["opt"] > 0 else 0.0
        for r in rows
    ]
    improved_lpc_over_lpf = [
        (r["layered_lp_cumulative"] - r["layered_lp_fixed"]) / r["opt"] if r["opt"] > 0 else 0.0
        for r in rows
    ]
    integrality_gap = [
        r["opt"] / r["layered_lp"] if r["layered_lp"] > 0 else INF for r in rows
    ]
    integrality_gap_fixed = [
        r["opt"] / r["layered_lp_fixed"] if r["layered_lp_fixed"] > 0 else INF for r in rows
    ]
    integrality_gap_cum = [
        r["opt"] / r["layered_lp_cumulative"] if r["layered_lp_cumulative"] > 0 else INF for r in rows
    ]
    dsum_gap = [
        r["d_sum_upper"] / r["opt"] if r["opt"] > 0 else INF for r in rows
    ]
    summary = {
        "class": label,
        "count": n,
        "avg_opt": avg(opt),
        "lb_chain_over_opt": {
            "avg": avg(lb), "min": min(lb), "max": max(lb),
            "strict_below": pct(lambda r: r["lb_chain"] < r["opt"] - eps),
            "equals_opt": pct(lambda r: abs(r["lb_chain"] - r["opt"]) <= eps),
        },
        "layered_lp_over_opt": {
            "avg": avg(lp), "min": min(lp), "max": max(lp),
            "strict_below": pct(lambda r: r["layered_lp"] < r["opt"] - eps),
            "equals_opt": pct(lambda r: abs(r["layered_lp"] - r["opt"]) <= eps),
        },
        "d_sum_upper_over_opt": {
            "avg": avg(ds), "min": min(ds), "max": max(ds),
            "strict_above": pct(lambda r: r["d_sum_upper"] > r["opt"] + eps),
            "equals_opt": pct(lambda r: abs(r["d_sum_upper"] - r["opt"]) <= eps),
        },
        "layered_lp_fixed_over_opt": {
            "avg": avg(lpf), "min": min(lpf), "max": max(lpf),
            "strict_below": pct(lambda r: r["layered_lp_fixed"] < r["opt"] - eps),
            "equals_opt": pct(lambda r: abs(r["layered_lp_fixed"] - r["opt"]) <= eps),
        },
        "layered_lp_cumulative_over_opt": {
            "avg": avg(lpc), "min": min(lpc), "max": max(lpc),
            "strict_below": pct(lambda r: r["layered_lp_cumulative"] < r["opt"] - eps),
            "equals_opt": pct(lambda r: abs(r["layered_lp_cumulative"] - r["opt"]) <= eps),
        },
        "lp_vs_lb_chain": {
            "lp_gt_lb_pct": pct(lambda r: r["layered_lp"] > r["lb_chain"] + eps),
            "lp_eq_lb_pct": pct(lambda r: abs(r["layered_lp"] - r["lb_chain"]) <= eps),
            "lp_lt_lb_pct": pct(lambda r: r["layered_lp"] < r["lb_chain"] - eps),
            "avg_gain_over_lb": avg(improved_lp_over_lb),
            "max_gain_over_lb": max(improved_lp_over_lb),
        },
        "lp_fixed_vs_lb_chain": {
            "lpfix_gt_lb_pct": pct(lambda r: r["layered_lp_fixed"] > r["lb_chain"] + eps),
            "lpfix_eq_lb_pct": pct(lambda r: abs(r["layered_lp_fixed"] - r["lb_chain"]) <= eps),
            "lpfix_lt_lb_pct": pct(lambda r: r["layered_lp_fixed"] < r["lb_chain"] - eps),
            "avg_gain_over_lb": avg(improved_lpf_over_lb),
            "max_gain_over_lb": max(improved_lpf_over_lb),
            "avg_gain_over_lp": avg(improved_lpf_over_lp),
            "max_gain_over_lp": max(improved_lpf_over_lp),
        },
        "lp_cumulative_vs_lb_chain": {
            "lpcum_gt_lb_pct": pct(lambda r: r["layered_lp_cumulative"] > r["lb_chain"] + eps),
            "lpcum_eq_lb_pct": pct(lambda r: abs(r["layered_lp_cumulative"] - r["lb_chain"]) <= eps),
            "lpcum_lt_lb_pct": pct(lambda r: r["layered_lp_cumulative"] < r["lb_chain"] - eps),
            "avg_gain_over_lb": avg([(r["layered_lp_cumulative"] - r["lb_chain"]) / r["opt"] if r["opt"] > 0 else 0.0 for r in rows]),
            "max_gain_over_lb": max([(r["layered_lp_cumulative"] - r["lb_chain"]) / r["opt"] if r["opt"] > 0 else 0.0 for r in rows]),
            "avg_gain_over_final_fix": avg(improved_lpc_over_lpf),
            "max_gain_over_final_fix": max(improved_lpc_over_lpf),
        },
        "integrality_gap_opt_over_lp": {
            "avg": avg(integrality_gap), "max": max(integrality_gap),
        },
        "integrality_gap_opt_over_lp_fixed": {
            "avg": avg(integrality_gap_fixed), "max": max(integrality_gap_fixed),
        },
        "integrality_gap_opt_over_lp_cumulative": {
            "avg": avg(integrality_gap_cum), "max": max(integrality_gap_cum),
        },
        "d_sum_gap_upper_over_opt": {
            "avg": avg(dsum_gap), "max": max(dsum_gap),
        },
        "best_lower_bound_over_opt": {
            "avg": avg([r["best_lower"] / r["opt"] if r["opt"] > 0 else 1.0 for r in rows]),
            "min": min([r["best_lower"] / r["opt"] if r["opt"] > 0 else 1.0 for r in rows]),
            "equals_opt": pct(lambda r: abs(r["best_lower"] - r["opt"]) <= eps),
            "strictly_above_lb_chain": pct(lambda r: r["best_lower"] > r["lb_chain"] + eps),
            "strictly_above_lp_fixed": pct(lambda r: r["best_lower"] > r["layered_lp_fixed"] + eps),
        },
        "gap_upper_minus_best_lower_over_opt": {
            "avg": avg([(r["d_sum_upper"] - r["best_lower"]) / r["opt"] if r["opt"] > 0 else 0.0 for r in rows]),
            "min": min([(r["d_sum_upper"] - r["best_lower"]) / r["opt"] if r["opt"] > 0 else 0.0 for r in rows]),
            "max": max([(r["d_sum_upper"] - r["best_lower"]) / r["opt"] if r["opt"] > 0 else 0.0 for r in rows]),
        },
    }
    return summary


def top_examples(rows: list[dict], key: str, reverse: bool = True, k: int = 5) -> list[dict]:
    def score(r):
        if key == "lp_gain_over_lb":
            return (r["layered_lp"] - r["lb_chain"]) / r["opt"]
        if key == "lp_gain_over_lp":
            return (r["layered_lp_fixed"] - r["layered_lp"]) / r["opt"]
        if key == "integrality_gap":
            return r["opt"] / r["layered_lp"]
        if key == "integrality_gap_fixed":
            return r["opt"] / r["layered_lp_fixed"]
        if key == "integrality_gap_cum":
            return r["opt"] / r["layered_lp_cumulative"]
        if key == "d_sum_gap":
            return r["d_sum_upper"] / r["opt"]
        if key == "lb_gap":
            return r["opt"] / r["lb_chain"]
        return r[key]

    return sorted(rows, key=score, reverse=reverse)[:k]


# ---------------------------------------------------------------------------
# Main experiment
# ---------------------------------------------------------------------------

def fuzz_tiny(seed: int, count: int) -> dict:
    """Supplementary random check on tiny instances (n<=5)."""
    rng = random.Random(seed)
    tested = 0
    lp_gt_lb = 0
    lp_eq_lb = 0
    max_diff = -INF
    for it in range(count):
        n = rng.randint(3, 5)
        edges = [((i,), (i + 1,), rng.randint(0, 10)) for i in range(n - 1)]
        for _ in range(rng.randint(1, 4)):
            k = rng.randint(1, min(3, n - 1))
            tl = tuple(sorted(rng.sample(range(n), k)))
            avail = [v for v in range(n) if v not in tl]
            if not avail:
                continue
            edges.append((tl, (rng.choice(avail),), rng.randint(0, 10)))
        hg = Hypergraph(n=n, sources=[0], targets=[n - 1], edges=edges,
                        name=f"tiny{it}")
        lb = lb_chain(hg)
        lp = layered_lp(hg)
        if lb == INF or lp == INF:
            continue
        tested += 1
        diff = lp - lb
        if diff > 1e-7:
            lp_gt_lb += 1
        elif abs(diff) <= 1e-7:
            lp_eq_lb += 1
        if diff > max_diff:
            max_diff = diff
    return {
        "tested": tested,
        "lp_gt_lb": lp_gt_lb,
        "lp_eq_lb": lp_eq_lb,
        "max_lp_minus_lb": max_diff,
    }


def run_experiments(seed: int = 2026, out: str | None = None, quick: bool = False,
                    compact_out: str | None = None, fuzz_count: int = 0) -> dict:
    rng = random.Random(seed)
    datasets: dict[str, list[Hypergraph]] = {}

    # 1. Constructed examples
    constructed = []
    # atomic sharing AND gadget: s->a(1), a->b(1), a->c(1), {b,c}->t(0)
    constructed.append(Hypergraph(
        n=5, sources=[0], targets=[4],
        edges=[((0,), (1,), 1), ((1,), (2,), 1), ((1,), (3,), 1),
               ((2, 3), (4,), 0)],
        name="constructed_sharing_AND"))
    # pure chain: s->a(1), a->t(2)
    constructed.append(Hypergraph(
        n=3, sources=[0], targets=[2],
        edges=[((0,), (1,), 1), ((1,), (2,), 2)],
        name="constructed_chain"))
    # two parallel AND options with different costs
    constructed.append(Hypergraph(
        n=6, sources=[0], targets=[5],
        edges=[((0,), (1,), 1), ((0,), (2,), 2), ((1, 2), (3,), 3),
               ((0,), (4,), 2), ((3, 4), (5,), 1)],
        name="constructed_parallel_AND"))
    # triangle set cover: sets {1,2}, {2,3}, {1,3}; OPT=2, fractional cover=1.5
    constructed.append(Hypergraph(
        n=7, sources=[0], targets=[4, 5, 6],
        edges=[((0,), (1,), 1), ((0,), (2,), 1), ((0,), (3,), 1),
               ((1,), (4,), 0), ((1,), (5,), 0),
               ((2,), (5,), 0), ((2,), (6,), 0),
               ((3,), (4,), 0), ((3,), (6,), 0)],
        name="constructed_set_cover_triangle"))
    datasets["constructed"] = constructed

    # unit-weight path chain family: exposes scaling of the original LP
    datasets["path_family"] = [
        Hypergraph(n=n, sources=[0], targets=[n - 1],
                   edges=[((i,), (i + 1,), 1) for i in range(n - 1)],
                   name=f"path_unit_n{n}")
        for n in range(3, 13)
    ]

    # 2. General acyclic random
    n_gen = 60 if quick else 200
    datasets["general_acyclic"] = [
        gen_general_acyclic(seed + 1000 + i, n=rng.randint(8, 11),
                            m_extra=rng.randint(6, 12))
        for i in range(n_gen)
    ]

    # 3. K&K hard regime
    n_kk = 60 if quick else 200
    datasets["kk_hard"] = [
        gen_kk_hard(seed + 2000 + i, n=rng.randint(9, 12),
                    m_extra=rng.randint(6, 14))
        for i in range(n_kk)
    ]

    # 4. Cyclic random
    n_cyc = 50 if quick else 150
    datasets["cyclic"] = [
        gen_cyclic(seed + 3000 + i, n=rng.randint(7, 9),
                   m_extra=rng.randint(5, 10))
        for i in range(n_cyc)
    ]

    # 5. Set cover
    n_sc = 40 if quick else 120
    datasets["set_cover"] = [
        gen_set_cover(seed + 4000 + i, q=rng.randint(4, 6), u=rng.randint(4, 6))
        for i in range(n_sc)
    ]

    # Validation on tiny instances: exact DP vs brute force (acyclic + cyclic)
    val_bruteforce = []
    for i in range(40):
        hg = gen_general_acyclic(seed + 9000 + i, n=5, m_extra=4)
        e1 = exact_opt(hg)
        e2 = brute_force_opt(hg)
        if abs(e1 - e2) > 1e-9:
            raise AssertionError(f"exact DP mismatch: {e1} vs {e2}")
        val_bruteforce.append((e1, e2))
    for i in range(15):
        hg = gen_cyclic(seed + 9500 + i, n=5, m_extra=3)
        e1 = exact_opt(hg)
        e2 = brute_force_opt(hg)
        if abs(e1 - e2) > 1e-9:
            raise AssertionError(f"cyclic exact DP mismatch: {e1} vs {e2}")
        val_bruteforce.append((e1, e2))

    all_rows: dict[str, list[dict]] = {}
    t0 = time.time()
    for cls, hgs in datasets.items():
        rows = []
        for hg in hgs:
            rows.append(evaluate(hg, check_bruteforce=(hg.n <= 6 and len(hg.edges) <= 14)))
        all_rows[cls] = rows
        print(f"[done] {cls}: {len(rows)} instances ({time.time() - t0:.1f}s)")

    bad = check_bounds([r for rows in all_rows.values() for r in rows])
    summaries = {cls: summarize(rows, cls) for cls, rows in all_rows.items()}

    # top examples per class (only informative keys)
    examples = {}
    for cls, rows in all_rows.items():
        examples[cls] = {
            "max_lp_gain_over_lb": top_examples(rows, "lp_gain_over_lb", k=3),
            "max_lp_fixed_gain_over_lp": top_examples(rows, "lp_gain_over_lp", k=3),
            "max_integrality_gap": top_examples(rows, "integrality_gap", k=3),
            "max_integrality_gap_fixed": top_examples(rows, "integrality_gap_fixed", k=3),
            "max_integrality_gap_cumulative": top_examples(rows, "integrality_gap_cum", k=3),
            "max_d_sum_gap": top_examples(rows, "d_sum_gap", k=3),
            "max_lb_gap": top_examples(rows, "lb_gap", k=3),
            "where_lp_below_lb": [r for r in rows if r["layered_lp"] < r["lb_chain"] - 1e-6][:3],
        }

    result = {
        "seed": seed,
        "validation": {
            "bruteforce_checks": len(val_bruteforce),
            "all_match": True,
            "diagnostics": bad,
            "tiny_fuzz": fuzz_tiny(seed + 12345, fuzz_count) if fuzz_count > 0 else None,
        },
        "summaries": summaries,
        "all_rows": all_rows,
        "examples": examples,
    }
    if out:
        with open(out, "w", encoding="utf-8") as f:
            json.dump(result, f, indent=2)
        print(f"[saved] {out}")
    if compact_out:
        compact_examples = {}
        for cls, ex in examples.items():
            compact_examples[cls] = {
                k: (v[:1] if k != "where_lp_below_lb" else v[:1])
                for k, v in ex.items()
            }
        compact = {
            "seed": seed,
            "validation": result["validation"],
            "summaries": summaries,
            "examples": compact_examples,
        }
        with open(compact_out, "w", encoding="utf-8") as f:
            json.dump(compact, f, indent=2)
        print(f"[saved compact] {compact_out}")
    return result


def print_summary(result: dict) -> None:
    print("\n=== Bounds sanity validation ===")
    print(json.dumps(result["validation"], indent=2, ensure_ascii=False))
    print("\n=== Summary per class ===")
    for cls, s in result["summaries"].items():
        print(f"\n--- {cls} (n_instances={s['count']}, avg OPT={s['avg_opt']:.3f}) ---")
        for key in ["lb_chain_over_opt", "layered_lp_over_opt",
                    "layered_lp_fixed_over_opt", "layered_lp_cumulative_over_opt",
                    "d_sum_upper_over_opt", "lp_vs_lb_chain",
                    "lp_fixed_vs_lb_chain", "lp_cumulative_vs_lb_chain",
                    "integrality_gap_opt_over_lp",
                    "integrality_gap_opt_over_lp_fixed",
                    "integrality_gap_opt_over_lp_cumulative",
                    "d_sum_gap_upper_over_opt", "best_lower_bound_over_opt",
                    "gap_upper_minus_best_lower_over_opt"]:
            msg = ", ".join(
                f"{k}={v:.4f}" if isinstance(v, float) else f"{k}={v:.1f}%"
                for k, v in s[key].items()
            )
            print(f"  {key}: {msg}")
    print("\n=== Top examples ===")
    for cls, ex in result["examples"].items():
        print(f"\n## {cls}")
        for label, rows in ex.items():
            if not rows:
                continue
            print(f"  {label}:")
            for r in rows:
                print(
                    f"    {r['name']} n={r['n']} m={r['m']} OPT={r['opt']:.3f} "
                    f"LB={r['lb_chain']:.3f} LP={r['layered_lp']:.3f} "
                    f"LPfix={r['layered_lp_fixed']:.3f} "
                    f"LPcum={r['layered_lp_cumulative']:.3f} "
                    f"best={r['best_lower']:.3f} "
                    f"Dsum={r['d_sum_upper']:.3f}"
                )


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=2026)
    ap.add_argument("--out", type=str, default=None)
    ap.add_argument("--compact-out", type=str, default=None)
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--fuzz-tiny", type=int, default=0)
    args = ap.parse_args()
    res = run_experiments(seed=args.seed, out=args.out, quick=args.quick,
                          compact_out=args.compact_out, fuzz_count=args.fuzz_tiny)
    print_summary(res)


if __name__ == "__main__":
    main()
