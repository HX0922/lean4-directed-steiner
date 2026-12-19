"""Random-weight perturbation experiment on Stage 4B chain-failing instances.

Question (Opus): on real reaction networks the non-nested cut packing closes the
integrality gap on all 650 instances where LB_chain < OPT under unit weights.
Is that zero gap an artifact of unit weights?

Protocol: take the 650 instances (committed selection file) and assign
independent random *integer* weights to the original edges of each dataset
(one global weight vector per dataset x family x seed, restricted to the
instance's doubly-reachable edges).  Integer weights keep every dual price and
`check` exact.  For each scenario we run:

  1. `evaluate`: chain, simultaneous, far/near/first sparse dual ascent + trim;
     every row where a checked packing equals a checked witness is already a
     strict zero-gap certificate (cut LP = OPT);
  2. for the remaining rows, a restricted cut-pool LP: collect every cut side
     produced by the base ascents and by `multi`-order ascents (seeds 0..S-1,
     n_orders=N), solve the dual packing LP
         max sum_c y_c  s.t.  sum_{c: e crosses c} y_c <= w_e,  y >= 0,
     apply greedy separation rounds w.r.t. the LP primal marginals, and finally
     verify *exactly* with `check` that the (integral) dual packing is feasible
     and with `Task.closure`/`_forward` that the (integral) primal witness is
     feasible.  When both sides are integral and have the same cost C, the full
     cut LP equals OPT = C: the restricted dual packing is a valid lower bound
     for the full cut LP, and the witness is a valid integer solution, so
     full-LP <= OPT can sandwich only at C.
  3. for rows still open after 2, an exact cut-LP separation plus pool ILP:
     batched separation MILPs (one exact objective x, several small
     perturbations) add violated cuts until the unperturbed separation optimum
     is >= 1 - 1e-6 (full cut LP proven equal to the restricted LP value);
     then the pool ILP  min w.x  s.t. all pool cuts, x binary  is solved to
     optimality.  The pool ILP relaxes the integer problem and, if its optimum
     reaches the target, is also a feasible witness, so OPT equals the ILP
     value and `exact_gap = OPT - cut_LP` is exact.

A row is *strictly certified* when a checked dual packing has value exactly
equal to a checked feasible witness cost; that is a proof of cut-LP = OPT.
`ceil`-certified only rounds a fractional dual up to the integer optimum.

Run from the repository root:

    python3 -m scripts.experiments.random_weight_perturbation
    python3 -m scripts.experiments.random_weight_perturbation \\
        --families uniform1000 --seeds 0 --workers 16
"""

from __future__ import annotations

import argparse
import json
import math
import os
import random
import time
import zlib
from fractions import Fraction
from math import ceil
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csr_matrix

from scripts.experiments.automatic_rank import distances
from scripts.experiments.cut_packing import (
    _Index, _ascent, _crossing_outside, _crossing_scan, _forward,
    _multi_simultaneous, _simultaneous, check, evaluate, thresholds,
)
from scripts.experiments.real_network_benchmark import (
    Dataset, default_data_dir, extract_task, cut_lp_value,
)
from scripts.steiner_sharing import bits

FAMILIES = ("uniform10", "uniform1000", "lognormal1", "lognormal2")

_DATASETS = {}
_WEIGHTS = {}
_POOL_SEEDS = 30
_POOL_ORDERS = 16
_SEP_ROUNDS = 20
_SEP_TRIES = 6
_LP_MAX_EDGES = 80
_LP_TIME_LIMIT = 60.0

BUCKETS = [(2, 10), (11, 50), (51, 100), (101, 500), (501, 1000), (1001, 10 ** 9)]


def bucket_name(edges):
    for lo, hi in BUCKETS:
        if lo <= edges <= hi:
            return f"{lo}-{hi}" if hi < 10 ** 9 else f"{lo}+"
    return str(BUCKETS[-1][0])


def make_weights(n_edges, family, dataset, seed):
    """Global random integer weights for one (dataset, family, seed)."""
    key = f"{dataset}:{family}:{seed}".encode()
    rng = random.Random((zlib.crc32(key) ^ 0x5EED5EED) & ((1 << 64) - 1))
    if family == "uniform10":
        return [rng.randint(1, 10) for _ in range(n_edges)]
    if family == "uniform1000":
        return [rng.randint(1, 1000) for _ in range(n_edges)]
    if family in ("lognormal1", "lognormal2"):
        sigma = 1.0 if family == "lognormal1" else 2.0
        return [max(1, int(round(math.exp(rng.gauss(0.0, sigma)) * 100.0)))
                for _ in range(n_edges)]
    raise ValueError(f"unknown weight family: {family}")


def _num(value):
    if isinstance(value, Fraction) and value.denominator == 1:
        return int(value)
    if isinstance(value, Fraction):
        return float(value)
    return value


def _check_witness(task, witness, upper):
    if witness is None:
        raise AssertionError("missing feasible witness")
    if task.targets & ~task.closure(paid=set(witness)):
        raise AssertionError("witness does not reach target")
    cost = sum(task.edges[i][2] for i in witness)
    if cost != upper:
        raise AssertionError(f"witness cost {cost} != reported upper {upper}")
    return cost


# ---------------------------------------------------------------------------
# Restricted cut-pool LP resolver


def pool_from_packs(task, idx, seeds, n_orders):
    """All distinct cut crossing-sets produced by base and multi ascents."""
    dist = distances(task, idx.costs)
    packs = [thresholds(task, dist), _simultaneous(idx)]
    for rule in ("far", "near", "first"):
        packs.append(_ascent(idx, dist, rule))
    for seed in seeds:
        packs.append(_multi_simultaneous(idx, dist, seed, n_orders))
    pool = {}
    for cuts in packs:
        for side, price in cuts.items():
            if price <= 0:
                continue
            key = frozenset(_crossing_outside(idx, idx.domain & ~side))
            if key:
                pool.setdefault(key, side)
    return pool


def solve_pool_lp(idx, pool):
    """Max sum_c y_c s.t. A y <= w, y >= 0.  Returns value, primal x, dual y."""
    cols = list(pool.keys())
    n_cols = len(cols)
    rows = []
    col_idx = []
    for j, key in enumerate(cols):
        for e in key:
            rows.append(e)
            col_idx.append(j)
    mat = csr_matrix(
        (np.ones(len(rows)), (rows, col_idx)), shape=(idx.E, n_cols))
    res = linprog(c=-np.ones(n_cols), A_ub=mat,
                  b_ub=np.array(idx.costs, dtype=float),
                  bounds=(0, None), method="highs")
    if not res.success:
        raise RuntimeError(f"cut-pool LP failed: {res.message}")
    y = np.asarray(res.x, dtype=float)
    # Dual marginals of `A y <= w` are -x with x >= 0 (edge prices).
    x = np.clip(-np.asarray(res.ineqlin.marginals, dtype=float), 0.0, 1.0)
    return float(-res.fun), x, y, cols


def greedy_separation(idx, x, rng, tries):
    """Heuristic separation: greedily block crossing edges of largest x.

    Vertices are singleton bit masks.  The sink side starts at a target, never
    contains a source or that target, and is grown by moving one tail vertex of
    a crossing edge into the sink side.  Returns (outside_mask, cut_value).
    """
    sources = idx.sources
    targets = list(bits(idx.targets))
    best_out = None
    best_val = 2.0

    def cut_value(outside):
        return float(sum(x[e] for e in _crossing_outside(idx, outside)))

    for target in targets:
        for trial in range(tries):
            outside = target
            while True:
                crossing = _crossing_outside(idx, outside)
                active = [e for e in crossing if x[e] > 1e-9]
                if not active:
                    break
                active.sort(key=lambda e: -x[e])
                chosen_edge = None
                choices = None
                for e in active:
                    opts = [v for v in bits(idx.tails[e])
                            if v != target and not (sources & v)
                            and not (outside & v)]
                    if opts:
                        chosen_edge = e
                        choices = opts
                        break
                if chosen_edge is None:
                    break
                # Randomized tie-breaking among the heaviest blockable edges.
                if trial > 0 and rng.random() < 0.35:
                    for e in active[1:4]:
                        opts = [v for v in bits(idx.tails[e])
                                if v != target and not (sources & v)
                                and not (outside & v)]
                        if opts:
                            choices = opts
                            break
                scored = []
                for v in choices[:12]:
                    val = cut_value(outside | v) + rng.random() * 1e-6
                    scored.append((val, v))
                _, add = min(scored)
                outside |= add
            val = cut_value(outside)
            if val < best_val:
                best_val, best_out = val, outside
    return best_out, best_val


def pool_lp_resolve(task, idx, ub_base, seeds, n_orders, sep_rounds, sep_tries):
    """Solve the restricted cut-pool LP, separate, and verify both sides."""
    pool = pool_from_packs(task, idx, seeds, n_orders)
    val, x, y, cols = solve_pool_lp(idx, pool)
    initial_pool = len(pool)
    rounds = 0
    added_total = 0
    for rnd in range(sep_rounds):
        rng = random.Random(9001 + rnd)
        new_cols = {}
        for _ in range(2):
            outside, cut_val = greedy_separation(idx, x, rng, sep_tries)
            if outside is None or cut_val >= 1.0 - 1e-6:
                continue
            key = frozenset(_crossing_outside(idx, outside))
            if key and key not in pool and key not in new_cols:
                new_cols[key] = idx.domain & ~outside
        if not new_cols:
            break
        pool.update(new_cols)
        added_total += len(new_cols)
        rounds = rnd + 1
        val, x, y, cols = solve_pool_lp(idx, pool)

    # --- exact primal verification -----------------------------------------
    chosen = 0
    x_frac = 0.0
    for i in range(idx.E):
        xi = float(x[i])
        x_frac += min(xi, 1.0 - xi)
        if xi > 0.5:
            chosen |= idx.edge_bits[i]
    reached, _ = _forward(idx, idx.zero_mask | chosen)
    primal_feasible = not bool(idx.targets & ~reached)
    primal_cost = None
    if primal_feasible:
        primal_cost = int(sum(idx.costs[i] for i in range(idx.E)
                              if chosen & idx.edge_bits[i]))

    # --- exact dual verification -------------------------------------------
    dual_exact = False
    dual_value = None
    dual_cuts = None
    dual_rational = False
    y_int = [int(round(float(v))) for v in y]
    y_dev = max((abs(float(v) - r) for v, r in zip(y, y_int)), default=0.0)

    def try_prices(prices, rational=False):
        nonlocal dual_exact, dual_value, dual_cuts, dual_rational
        if not any(prices):
            return False
        packing = {}
        for key, price in zip(cols, prices):
            if price > 0:
                packing[pool[key]] = price
        try:
            lower, _ = check(task, packing)
        except ValueError:
            return False
        if dual_value is None or lower > dual_value:
            dual_exact = True
            dual_value = int(lower) if Fraction(lower).denominator == 1 else lower
            dual_cuts = len(packing)
            dual_rational = rational
        return dual_value == primal_cost or dual_value == ub_base

    if y_dev <= 1e-6:
        try_prices(y_int)
    # Floor of any feasible y is feasible; it can still hit an exact value.
    y_floor = [int(math.floor(float(v) + 1e-9)) for v in y]
    if (not dual_exact or dual_value not in (primal_cost, ub_base)) and y_floor != y_int:
        try_prices(y_floor)
    # Rational reconstruction: HiGHS basic solutions of 0/1 packing LPs have
    # small denominators in these instances.  `check` verifies exact Fraction
    # feasibility; the total must equal the certified primal cost.
    if not (dual_exact and dual_value == primal_cost):
        for denom in (2, 10, 100, 1000, 10000, 100000, 1000000):
            prices = []
            for v in y:
                fv = float(v)
                prices.append(Fraction(0) if fv <= 1e-7
                              else Fraction(fv).limit_denominator(denom))
            total = sum(prices, Fraction(0))
            if total != primal_cost and total != ub_base:
                continue
            if try_prices(prices, rational=True):
                break

    exact_closed = bool(
        dual_exact
        and ((primal_feasible and primal_cost == dual_value)
             or ub_base == dual_value)
    )
    numeric_closed = bool(
        (not exact_closed)
        and primal_feasible
        and abs(val - primal_cost) <= 1e-5 * max(1.0, float(primal_cost))
    )
    return {
        "lp_pool_value": round(val, 6),
        "pool_size": len(pool),
        "pool_initial": initial_pool,
        "pool_sep_rounds": rounds,
        "pool_sep_added": added_total,
        "primal_feasible": primal_feasible,
        "primal_cost": primal_cost,
        "x_l1_fractional": round(x_frac, 6),
        "x_integral": bool(x_frac <= 1e-6),
        "y_max_integer_deviation": round(y_dev, 9),
        "dual_exact": dual_exact,
        "dual_value": dual_value,
        "dual_cuts": dual_cuts,
        "dual_rational": dual_rational,
        "exact_closed": exact_closed,
        "numeric_closed": numeric_closed,
    }


def exact_cut_lp_opt(task, idx, *, seed=0, batch=8, rounds=30,
                     sep_time_limit=8.0, ilp_time_limit=30.0,
                     ilp_iters=20, time_cap=120.0):
    """Exact full cut-LP value by batched separation, then exact pool ILP.

    The unperturbed separation MILP (b=0) is solved to optimality: when its
    optimum is >= 1 - 1e-6 the current LP primal satisfies every cut, so the
    restricted dual packing value equals the full cut LP value.  Perturbed
    separation objectives (b>0) only generate extra valid violated cuts to
    speed up convergence.

    The final pool ILP  min w.x  s.t. all pool cuts, x binary  is a relaxation
    of the original integer problem.  If its optimal solution reaches the
    target, its cost C satisfies OPT <= C (witness) and OPT >= C (relaxation),
    so OPT = C.  Comparing C with the exact cut LP gives the exact integrality
    gap.
    """
    t0 = time.perf_counter()
    pool = pool_from_packs(task, idx, range(_POOL_SEEDS), _POOL_ORDERS)
    val, x, y, cols = solve_pool_lp(idx, pool)
    rng = np.random.default_rng(seed)

    # --- separation MILP over sink-side variables x_v (binary) + b_e, z_e ----
    domain_vertices = [vv.bit_length() - 1 for vv in bits(idx.domain)]
    local = {vv: j for j, vv in enumerate(domain_vertices)}
    nv = len(domain_vertices)
    source_idx = [local[vv.bit_length() - 1] for vv in bits(idx.sources)]
    target_idx = [local[vv.bit_length() - 1] for vv in bits(idx.targets)]
    tails = [[local[vv.bit_length() - 1] for vv in bits(tt)]
             for tt in idx.tails]
    heads = [[local[vv.bit_length() - 1] for vv in bits(hh)]
             for hh in idx.heads]
    n_vars = nv + 2 * idx.E
    integrality = np.zeros(n_vars)
    integrality[:nv] = 1
    lower = np.zeros(n_vars)
    upper = np.ones(n_vars)
    for j in source_idx:
        lower[j] = upper[j] = 1.0
    a_rows = []
    lb = []
    ub = []
    if target_idx:
        a_rows.append(tuple((j, -1.0) for j in target_idx))
        lb.append(-float(len(target_idx) - 1))
        ub.append(np.inf)
    for i in range(idx.E):
        b_i = nv + i
        z_i = nv + idx.E + i
        for h in heads[i]:
            a_rows.append(((h, 1.0), (b_i, 1.0)))
            lb.append(1.0)
            ub.append(np.inf)
        coeffs = [(z_i, 1.0), (b_i, -1.0)] + [(vv, -1.0) for vv in tails[i]]
        a_rows.append(tuple(coeffs))
        lb.append(-float(len(tails[i])))
        ub.append(np.inf)
    r_ind = []
    c_ind = []
    vals = []
    for r, terms in enumerate(a_rows):
        for col, value in terms:
            r_ind.append(r)
            c_ind.append(col)
            vals.append(value)
    sep_mat = csr_matrix((vals, (r_ind, c_ind)), shape=(len(a_rows), n_vars))
    sep_cons = LinearConstraint(sep_mat, np.array(lb), np.array(ub))

    lp_proven = False
    added_total = 0
    rounds_used = 0
    for rnd in range(rounds):
        added = 0
        for b in range(batch):
            obj = np.zeros(n_vars)
            if b == 0:
                obj[nv + idx.E:nv + 2 * idx.E] = x
            else:
                obj[nv + idx.E:nv + 2 * idx.E] = x + rng.random(idx.E) * 0.02
            sep = milp(c=obj, integrality=integrality,
                       bounds=Bounds(lower, upper), constraints=sep_cons,
                       options={"time_limit": sep_time_limit, "disp": False,
                                "mip_rel_gap": 0.0})
            if b == 0 and sep.success and float(sep.fun) >= 1.0 - 1e-6:
                lp_proven = True
                break
            if sep.x is None:
                continue
            side = 0
            for j in range(nv):
                if sep.x[j] > 0.5:
                    side |= 1 << domain_vertices[j]
            crossing = _crossing_scan(task, side)
            cut_value = float(sum(x[i] for i in crossing))
            if cut_value < 1.0 - 1e-6:
                key = frozenset(crossing)
                if key and key not in pool:
                    pool[key] = side
                    added += 1
        if lp_proven or added == 0:
            break
        added_total += added
        rounds_used = rnd + 1
        val, x, y, cols = solve_pool_lp(idx, pool)
        if time.perf_counter() - t0 > time_cap:
            break

    # --- pool ILP: relaxation lower bound + witness upper bound -------------
    costs = np.array(idx.costs, dtype=float)
    ilp_opt = None
    ilp_iters_used = 0
    for it in range(ilp_iters):
        col_list = list(pool.keys())
        n_cols = len(col_list)
        r_ind = []
        c_ind = []
        for j, key in enumerate(col_list):
            for e in key:
                r_ind.append(j)
                c_ind.append(e)
        mat = csr_matrix((np.ones(len(r_ind)), (r_ind, c_ind)),
                         shape=(n_cols, idx.E))
        res = milp(c=costs, integrality=np.ones(idx.E),
                   bounds=Bounds(np.zeros(idx.E), np.ones(idx.E)),
                   constraints=LinearConstraint(
                       mat, np.ones(n_cols), np.full(n_cols, np.inf)),
                   options={"time_limit": ilp_time_limit, "disp": False,
                            "mip_rel_gap": 0.0})
        ilp_iters_used = it
        if not res.success or res.x is None:
            break
        chosen = 0
        for i, value in enumerate(res.x):
            if value > 0.5:
                chosen |= idx.edge_bits[i]
        reached, _ = _forward(idx, idx.zero_mask | chosen)
        if not (idx.targets & ~reached):
            witness_cost = int(sum(idx.costs[i] for i in range(idx.E)
                                   if chosen & idx.edge_bits[i]))
            if witness_cost == int(round(float(res.fun))):
                ilp_opt = witness_cost
            break
        outside = idx.domain & ~reached
        crossing = _crossing_outside(idx, outside)
        key = frozenset(crossing)
        if not key or key in pool:
            break
        pool[key] = idx.domain & ~outside
        if time.perf_counter() - t0 > time_cap + 60.0:
            break

    return {
        "exact_lp_proven": bool(lp_proven),
        "exact_lp_value": round(val, 4),
        "exact_pool": len(pool),
        "exact_rounds": rounds_used,
        "exact_sep_cuts": added_total,
        "exact_opt": ilp_opt,
        "exact_ilp_iters": ilp_iters_used,
        "exact_gap": (round(ilp_opt - val, 6)
                      if ilp_opt is not None and lp_proven else None),
        "exact_seconds": round(time.perf_counter() - t0, 2),
    }


# ---------------------------------------------------------------------------


def solve_one(item):
    """One (family, seed, dataset, target) row: base + pool-LP fallback."""
    family, seed, name, target = item
    ds = _DATASETS[name]
    costs = _WEIGHTS[(name, family, seed)]
    task, vertices, edges = extract_task(ds, target, costs=costs)
    t0 = time.perf_counter()
    idx = _Index(task)
    res = evaluate(task, _index=idx)
    if res is None or res["witness"] is None:
        raise AssertionError(f"no witness for {name}:{target} ({family}, seed {seed})")
    lb_chain = _num(res["candidates"]["chain"]["lower"])
    lb_base = res["lower"]
    ub_base = int(res["upper"])
    _check_witness(task, res["witness"], ub_base)
    t1 = time.perf_counter()
    row = {
        "dataset": name,
        "target": target,
        "family": family,
        "seed": seed,
        "dr_vertices": vertices,
        "dr_edges": edges,
        "lb_chain": lb_chain,
        "lb_base": _num(lb_base),
        "ub_base": ub_base,
        "cuts_base": res["cuts"],
        "rule_base": res["rule"],
        "base_strict_certified": bool(lb_base == ub_base),
        "base_ceil_certified": bool(ceil(lb_base) == ub_base),
        "pool_ran": False,
    }
    lb = lb_base
    ub = ub_base
    opt = ub_base if lb_base == ub_base else None
    method = "base" if lb_base == ub_base else "unresolved"
    if lb_base != ub_base:
        info = pool_lp_resolve(
            task, idx, ub_base, seeds=range(_POOL_SEEDS),
            n_orders=_POOL_ORDERS, sep_rounds=_SEP_ROUNDS,
            sep_tries=_SEP_TRIES)
        row.update(info)
        row["pool_ran"] = True
        if info["dual_exact"]:
            lb = max(lb, info["dual_value"])
            method = "pool_lp"
        if info["primal_feasible"]:
            ub = min(ub, info["primal_cost"])
        if info["exact_closed"]:
            opt = info["dual_value"]
            method = "pool_lp_exact"
        elif info["numeric_closed"]:
            opt = info["primal_cost"]
            method = "pool_lp_numeric"
    if opt is None:
        seed_exact = zlib.crc32(
            f"{name}:{family}:{seed}:{target}".encode()) & 0xFFFFFFFF
        info = exact_cut_lp_opt(task, idx, seed=seed_exact)
        row.update(info)
        if info["exact_lp_proven"]:
            lb = max(lb, info["exact_lp_value"])
        if info["exact_opt"] is not None:
            opt = info["exact_opt"]
            ub = min(ub, info["exact_opt"])
            method = "exact_lp_ilp"
    row.update({
        "lb": _num(lb),
        "ub": int(ub),
        "opt": opt,
        "method": method,
        "certified_exact": bool(opt is not None and method != "pool_lp_numeric"),
        "certified": bool(opt is not None),
        "rel_gap_final": 0.0 if opt is not None else (
            float((ub - lb) / ub) if ub else 0.0),
        "rel_gap_base": float((ub_base - lb_base) / ub_base) if ub_base else 0.0,
        "rel_gap_chain": float((ub - lb_chain) / ub) if ub else 0.0,
        "seconds": round(time.perf_counter() - t0, 4),
        "base_seconds": round(t1 - t0, 4),
    })
    return row


def analyze_small_residual(item):
    """Exact full cut LP for small unresolved rows (separation MILP)."""
    row_idx, family, seed, name, target = item
    ds = _DATASETS[name]
    costs = _WEIGHTS[(name, family, seed)]
    task, _, _ = extract_task(ds, target, costs=costs)
    try:
        lp = cut_lp_value(task, time_limit=_LP_TIME_LIMIT)
        return row_idx, {
            "cut_lp_exact": lp["lp_value"],
            "cut_lp_iterations": lp["iterations"],
            "cut_lp_seconds": lp["seconds"],
        }
    except Exception as exc:  # pragma: no cover - diagnostic fallback
        return row_idx, {"cut_lp_error": str(exc)}


def _mean(values):
    return round(sum(values) / len(values), 6) if values else None


def summarize(rows):
    out = {}
    n = len(rows)
    out["n"] = n
    out["base_strict_certified"] = sum(1 for r in rows if r["base_strict_certified"])
    out["pool_ran"] = sum(1 for r in rows if r["pool_ran"])
    out["pool_exact_closed"] = sum(
        1 for r in rows if r["pool_ran"] and r.get("exact_closed"))
    out["pool_numeric_closed"] = sum(
        1 for r in rows if r["pool_ran"] and r.get("numeric_closed")
        and not r.get("exact_closed"))
    out["exact_lp_ilp_closed"] = sum(
        1 for r in rows if r["method"] == "exact_lp_ilp")
    out["exact_lp_proven"] = sum(1 for r in rows if r.get("exact_lp_proven"))
    out["max_exact_integrality_gap"] = (
        round(max((r.get("exact_gap") or 0.0) for r in rows), 6) if rows else None)
    out["certified_exact"] = sum(1 for r in rows if r["certified_exact"])
    out["certified_including_numeric"] = sum(1 for r in rows if r["certified"])
    out["unresolved"] = n - out["certified_including_numeric"]
    out["chain_tight"] = sum(1 for r in rows if r["lb_chain"] == r["ub"])
    out["pool_strictly_above_chain"] = sum(
        1 for r in rows if r["opt"] is not None and r["opt"] > r["lb_chain"])
    out["total_lb_base"] = _num(sum(r["lb_base"] for r in rows))
    out["total_ub_base"] = int(sum(r["ub_base"] for r in rows))
    out["total_lb"] = _num(sum(r["lb"] for r in rows))
    out["total_ub"] = int(sum(r["ub"] for r in rows))
    out["total_opt_certified"] = int(sum(
        r["opt"] for r in rows if r["opt"] is not None))
    out["mean_rel_gap_base"] = _mean(
        [r["rel_gap_base"] for r in rows if r["ub_base"]])
    out["mean_rel_gap_final"] = _mean(
        [r["rel_gap_final"] for r in rows if r["ub"]])
    out["max_rel_gap_final"] = (
        round(max(r["rel_gap_final"] for r in rows), 6) if rows else None)
    out["chain_mean_rel_gap"] = _mean(
        [(r["ub"] - r["lb_chain"]) / r["ub"] for r in rows if r["ub"]])
    out["base_total_shortfall"] = int(sum(r["ub_base"] - r["lb_base"] for r in rows))
    out["pool_total_gain_over_base_lb"] = int(sum(
        r["opt"] - r["lb_base"] for r in rows
        if r["opt"] is not None and r["opt"] > r["lb_base"]))
    out["pool_total_improvement_over_base_ub"] = int(sum(
        r["ub_base"] - r["opt"] for r in rows
        if r["opt"] is not None and r["opt"] < r["ub_base"]))
    resolved = [r for r in rows if r["pool_ran"] and r["opt"] is not None]
    out["pool_avg_initial_cuts"] = _mean([r["pool_initial"] for r in resolved])
    out["pool_avg_final_cuts"] = _mean([r["pool_size"] for r in resolved])
    out["pool_avg_sep_rounds"] = _mean([r["pool_sep_rounds"] for r in resolved])
    out["avg_seconds"] = _mean([r["seconds"] for r in rows])
    out["total_seconds_solver"] = round(sum(r["seconds"] for r in rows), 2)
    return out


def summary_protocol(families):
    return {
        "weight_families": {
            "uniform10": "Uniform{1,...,10}",
            "uniform1000": "Uniform{1,...,1000}",
            "lognormal1": "max(1, round(100*exp(N(0,1))))",
            "lognormal2": "max(1, round(100*exp(N(0,2))))",
        },
        "families_run": list(families),
        "weight_assignment": "one global integer weight per original dataset edge "
                             "for each (dataset, family, seed), restricted to the "
                             "instance's doubly-reachable edges",
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-dir", default=str(default_data_dir()))
    parser.add_argument("--datasets", nargs="+", default=["nci_pid", "reactome"])
    parser.add_argument("--selection",
                        default="scripts/experiments/random_weight_selection.json")
    parser.add_argument("--all-targets", action="store_true",
                        help="Ignore selection; run every reachable target (control).")
    parser.add_argument("--families", nargs="+", default=list(FAMILIES),
                        choices=list(FAMILIES))
    parser.add_argument("--seeds", nargs="+", type=int, default=[0, 1, 2])
    parser.add_argument("--workers", type=int,
                        default=min(16, os.cpu_count() or 1))
    parser.add_argument("--limit", type=int, default=None)
    parser.add_argument("--pool-seeds", type=int, default=30)
    parser.add_argument("--pool-orders", type=int, default=16)
    parser.add_argument("--sep-rounds", type=int, default=20)
    parser.add_argument("--sep-tries", type=int, default=6)
    parser.add_argument("--lp-max-edges", type=int, default=80,
                        help="Run exact full cut-LP separation MILP only on "
                             "unresolved rows with at most this many edges.")
    parser.add_argument("--lp-time-limit", type=float, default=60.0)
    parser.add_argument("--full-out",
                        default=".lake/random_weight_perturbation_full.json")
    parser.add_argument("--summary-out",
                        default="scripts/experiments/random_weight_perturbation_results.json")
    args = parser.parse_args(argv)

    global _POOL_SEEDS, _POOL_ORDERS, _SEP_ROUNDS, _SEP_TRIES
    global _LP_MAX_EDGES, _LP_TIME_LIMIT
    _POOL_SEEDS = args.pool_seeds
    _POOL_ORDERS = args.pool_orders
    _SEP_ROUNDS = args.sep_rounds
    _SEP_TRIES = args.sep_tries
    _LP_MAX_EDGES = args.lp_max_edges
    _LP_TIME_LIMIT = args.lp_time_limit

    data_dir = Path(args.data_dir)
    datasets = {}
    for name in args.datasets:
        datasets[name] = Dataset(name, data_dir)
        _DATASETS[name] = datasets[name]

    if args.all_targets:
        instances = []
        for name in args.datasets:
            for target in datasets[name].targets_list():
                instances.append({"dataset": name, "target": target})
    else:
        with open(args.selection) as fh:
            selection = json.load(fh)
        instances = [rec for rec in selection["instances"]
                     if rec["dataset"] in datasets]
    if args.limit is not None:
        instances = instances[:args.limit]
    print(f"selected {len(instances)} instances from {args.datasets}")

    for name in args.datasets:
        n_edges = len(datasets[name].raw_edges)
        for family in args.families:
            for seed in args.seeds:
                _WEIGHTS[(name, family, seed)] = make_weights(
                    n_edges, family, name, seed)

    work = [(family, seed, rec["dataset"], rec["target"])
            for family in args.families
            for seed in args.seeds
            for rec in instances]
    print(f"scenarios={len(args.families) * len(args.seeds)} rows={len(work)} "
          f"workers={args.workers}")

    rows = []
    t0 = time.perf_counter()
    if args.workers > 1 and len(work) > 1:
        import multiprocessing as mp
        ctx = mp.get_context("fork")
        with ctx.Pool(processes=args.workers) as pool:
            for i, row in enumerate(
                    pool.imap_unordered(solve_one, work, chunksize=4), 1):
                rows.append(row)
                if i % 100 == 0 or i == len(work):
                    print(f"  solved {i}/{len(work)} in "
                          f"{time.perf_counter() - t0:.1f}s", flush=True)
    else:
        for i, item in enumerate(work, 1):
            rows.append(solve_one(item))
            if i % 100 == 0 or i == len(work):
                print(f"  solved {i}/{len(work)} in "
                      f"{time.perf_counter() - t0:.1f}s", flush=True)
    elapsed = time.perf_counter() - t0
    rows.sort(key=lambda r: (r["family"], r["seed"], r["dataset"], r["target"]))
    print(f"solved {len(rows)} rows in {elapsed:.1f}s; "
          f"base strict={sum(1 for r in rows if r['base_strict_certified'])}; "
          f"pool exact={sum(1 for r in rows if r.get('exact_closed'))}; "
          f"pool numeric={sum(1 for r in rows if r.get('numeric_closed'))}; "
          f"exact_lp_ilp={sum(1 for r in rows if r['method'] == 'exact_lp_ilp')}; "
          f"unresolved={sum(1 for r in rows if not r['certified'])}")

    # Exact full cut LP diagnostic for small unresolved rows.
    small_unresolved = [
        (i, r["family"], r["seed"], r["dataset"], r["target"])
        for i, r in enumerate(rows)
        if not r["certified"] and r["dr_edges"] <= _LP_MAX_EDGES
    ]
    if small_unresolved:
        print(f"exact full cut-LP diagnostic on {len(small_unresolved)} small "
              f"unresolved rows")
        for i, out in [analyze_small_residual(item) for item in small_unresolved]:
            rows[i].update(out)

    scenarios = {}
    for family in args.families:
        for seed in args.seeds:
            sub = [r for r in rows if r["family"] == family and r["seed"] == seed]
            s = summarize(sub)
            s["by_bucket"] = []
            for lo, hi in BUCKETS:
                group = [r for r in sub if lo <= r["dr_edges"] <= hi]
                if not group:
                    continue
                s["by_bucket"].append({
                    "bucket": bucket_name(lo),
                    "n": len(group),
                    "base_strict_certified": sum(
                        1 for r in group if r["base_strict_certified"]),
                    "pool_exact_closed": sum(
                        1 for r in group if r.get("exact_closed")),
                    "certified": sum(1 for r in group if r["certified"]),
                    "chain_tight": sum(1 for r in group if r["lb_chain"] == r["ub"]),
                    "mean_rel_gap_base": _mean([r["rel_gap_base"] for r in group]),
                    "mean_rel_gap_final": _mean([r["rel_gap_final"] for r in group]),
                })
            scenarios[f"{family}:seed{seed}"] = s
    by_family = {}
    for family in args.families:
        by_family[family] = summarize([r for r in rows if r["family"] == family])

    residual_rows = [
        {k: r.get(k) for k in (
            "dataset", "target", "family", "seed", "dr_edges", "lb_chain",
            "lb_base", "ub_base", "lb", "ub", "opt", "method", "rel_gap_final",
            "lp_pool_value", "pool_size", "pool_initial", "pool_sep_rounds",
            "pool_sep_added", "primal_feasible", "primal_cost",
            "x_l1_fractional", "x_integral", "y_max_integer_deviation",
            "dual_exact", "dual_value", "dual_cuts", "dual_rational", "exact_closed",
            "numeric_closed", "exact_lp_proven", "exact_lp_value", "exact_pool",
            "exact_rounds", "exact_sep_cuts", "exact_opt", "exact_ilp_iters",
            "exact_gap", "exact_seconds", "base_strict_certified", "certified")}
        for r in rows if not r["base_strict_certified"]
    ]
    residual_rows.sort(
        key=lambda r: (r["family"], r["seed"], r["dataset"], r["target"]))

    summary = {
        "generated_by": "scripts/experiments/random_weight_perturbation.py",
        "protocol": {
            **summary_protocol(args.families),
            "selection": "Stage 4B instances with lb_pack > lb_chain (650/4834); "
                         "LB_chain strictly below certified OPT under unit weights",
            "all_targets": bool(args.all_targets),
            "certified": "base: checked dual packing value == checked feasible "
                         "witness cost (strict zero cut-LP gap). pool: restricted "
                         "dual packing LP over ascent-generated cuts, then exact "
                         "`check` on an integer dual packing and exact `Task.closure` "
                         "on an integer witness; equal cost C proves full cut LP = "
                         "OPT = C. numeric: integral witness cost equals the LP "
                         "value to 1e-5 relative but no integer dual was extracted. "
                         "exact_lp_ilp: rows still open after pool resolution get "
                         "batched separation MILP cuts until the LP separation "
                         "optimum is >= 1 (full cut LP proven), then a pool ILP "
                         "whose optimal solution reaches the target (OPT proven "
                         "equal to the ILP value); exact_gap = OPT - cut_LP.",
            "pool": {
                "seeds": _POOL_SEEDS, "orders": _POOL_ORDERS,
                "separation_rounds": _SEP_ROUNDS,
                "separation_tries": _SEP_TRIES,
            },
            "lp_max_edges": _LP_MAX_EDGES,
        },
        "elapsed_seconds": round(time.perf_counter() - t0, 2),
        "workers": args.workers,
        "instances": len(instances),
        "scenarios": scenarios,
        "by_family": by_family,
        "residual_rows": residual_rows,
    }
    Path(args.full_out).parent.mkdir(parents=True, exist_ok=True)
    with open(args.full_out, "w") as fh:
        json.dump({"protocol": summary["protocol"], "rows": rows}, fh,
                  separators=(",", ":"))
    Path(args.summary_out).parent.mkdir(parents=True, exist_ok=True)
    with open(args.summary_out, "w") as fh:
        json.dump(summary, fh, indent=2, ensure_ascii=False)

    print(f"wrote full rows to {args.full_out}")
    print(f"wrote summary to {args.summary_out}")
    for key, s in scenarios.items():
        print(f"{key}: base={s['base_strict_certified']}/{s['n']} "
              f"pool_exact={s['pool_exact_closed']} "
              f"pool_numeric={s['pool_numeric_closed']} "
              f"certified={s['certified_including_numeric']}/{s['n']} "
              f"chain_tight={s['chain_tight']} "
              f"mean_gap_base={s['mean_rel_gap_base']} "
              f"mean_gap_final={s['mean_rel_gap_final']} "
              f"gain_base_lb={s['pool_total_gain_over_base_lb']} "
              f"imp_base_ub={s['pool_total_improvement_over_base_ub']}")


if __name__ == "__main__":
    main()
