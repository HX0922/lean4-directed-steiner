"""Stage 4B: full benchmark on real NCI-PID and Reactome reaction hypergraphs.

Data live outside Git (see data/hypergraphs/dsh/*.json from the team data
landing job). For each reachable target we build the single-target
doubly-reachable subgraph (forward-reachable hyperedges whose head can reach the
target through forward-reachable hyperedges) and compare:

  * LB_chain: nested-cut / chain potential lower bound;
  * LB_pack:  ceiling of the best packing (chain, simultaneous, far/near/first);
  * UB:       trimmed feasible witness (exact cost; zero gap certifies OPT);
  * multi-cut ascent, then a cutting-plane ILP only for remaining gaps.

Run from the repository root, e.g.:

    python3 -m scripts.experiments.real_network_benchmark --workers 16
    python3 -m scripts.experiments.real_network_benchmark --limit 50 \\
        --summary-out .lake/smoke_summary.json --full-out .lake/smoke_full.json

The script never writes into the dataset directory and never imports data into
Git; pass --data-dir explicitly if the datasets live elsewhere.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction
from math import ceil, inf
from pathlib import Path

from scripts.experiments.cut_packing import (
    _Index, check, evaluate, multi_cut_packing,
)
from scripts.steiner_sharing import Task, bits

_DATASETS = {}
_INSTANCE_META = {}


def default_data_dir():
    here = Path(__file__).resolve().parents[2]
    candidates = [
        here / "data" / "hypergraphs" / "dsh",
        here.parent / "_base" / "data" / "hypergraphs" / "dsh",
    ]
    for path in candidates:
        if (path / "nci_pid.json").exists():
            return path
    return candidates[0]


class Dataset:
    """Read-only view of one hypergraph plus its forward-reachable subgraph."""

    def __init__(self, name, data_dir):
        path = Path(data_dir) / f"{name}.json"
        with open(path) as fh:
            data = json.load(fh)
        self.name = name
        self.n = data["n"]
        self.sources = set(data["sources"])
        self.targets = list(data["targets"])
        edges = data["edges"]
        self.raw_edges = edges
        self.tail_sets = [frozenset(e["tail"]) for e in edges]
        self.head_sets = [frozenset(e["head"]) for e in edges]
        self.costs = []
        for e in edges:
            w = e["w"]
            if isinstance(w, float) and w.is_integer():
                w = int(w)
            self.costs.append(w)
        in_tail = defaultdict(list)
        for i, tail in enumerate(self.tail_sets):
            for v in tail:
                in_tail[v].append(i)
        # Forward reachable hyperedges and vertices (Kahn-style fixed point).
        reached = set(self.sources)
        remaining = [len(t) for t in self.tail_sets]
        vertex_queue = deque()
        ready = deque()
        for i, tail in enumerate(self.tail_sets):
            remaining[i] -= sum(1 for v in tail if v in reached)
            if remaining[i] == 0:
                ready.append(i)
        while vertex_queue or ready:
            while ready:
                i = ready.popleft()
                for w in self.head_sets[i]:
                    if w not in reached:
                        reached.add(w)
                        vertex_queue.append(w)
            while vertex_queue:
                v = vertex_queue.popleft()
                for i in in_tail[v]:
                    remaining[i] -= 1
                    if remaining[i] == 0:
                        ready.append(i)
        self.forward_vertices = reached
        self.r_edges = [i for i, r in enumerate(remaining) if r == 0]
        self.r_flag = bytearray(len(edges))
        r_head_to_edges = defaultdict(list)
        for i in self.r_edges:
            self.r_flag[i] = 1
            for v in self.head_sets[i]:
                r_head_to_edges[v].append(i)
        # Insertion order of r_edges is ascending edge ID, so adjacency lists
        # are ascending too; backward BFS below still sorts dr IDs explicitly.
        self.r_head_to_edges = r_head_to_edges
        meta_path = Path(data_dir) / f"{name}.json.instances.json"
        self.target_records = {}
        if meta_path.exists():
            with open(meta_path) as fh:
                for rec in json.load(fh)["targets"]:
                    self.target_records[rec["target"]] = rec

    def targets_list(self):
        by_target = {t: i for i, t in enumerate(self.targets)}
        reachable = [t for t in self.targets if t in self.forward_vertices]
        return sorted(reachable, key=lambda t: by_target.get(t, t))


def extract_task(ds: Dataset, target, costs=None):
    """Single-target doubly-reachable subgraph, relabelled to local bits.

    `costs`, if given, is an alternative global edge-cost vector indexed by
    the dataset's original edge IDs (used by weight-perturbation experiments).
    """
    if costs is None:
        costs = ds.costs
    backward = {target}
    queue = deque([target])
    dr_set = set()
    r_head = ds.r_head_to_edges
    tail_sets = ds.tail_sets
    while queue:
        v = queue.popleft()
        for i in r_head.get(v, ()):
            if i in dr_set:
                continue
            dr_set.add(i)
            for w in tail_sets[i]:
                if w not in backward:
                    backward.add(w)
                    queue.append(w)
    dr = sorted(dr_set)
    verts = set()
    for i in dr:
        verts.update(tail_sets[i])
        verts.update(ds.head_sets[i])
    verts.add(target)
    verts.update(ds.sources & backward)
    verts = sorted(verts)
    local = {v: j for j, v in enumerate(verts)}
    edges = []
    for i in dr:
        tail = 0
        for v in tail_sets[i]:
            tail |= 1 << local[v]
        head = 0
        for v in ds.head_sets[i]:
            head |= 1 << local[v]
        edges.append((tail, head, costs[i]))
    sources_mask = 0
    for v in ds.sources:
        j = local.get(v)
        if j is not None:
            sources_mask |= 1 << j
    task = Task(sources_mask, 1 << local[target], tuple(edges))
    return task, len(verts), len(dr)


def _json_num(value):
    if isinstance(value, Fraction) and value.denominator == 1:
        return int(value)
    if isinstance(value, Fraction):
        return float(value)
    return value


def solve_one(item):
    name, target = item
    ds = _DATASETS[name]
    t0 = time.perf_counter()
    task, vertices, edges = extract_task(ds, target)
    t1 = time.perf_counter()
    result = evaluate(task)
    t2 = time.perf_counter()
    if result is None:
        return {
            "dataset": name, "target": target, "dr_vertices": vertices,
            "dr_edges": edges, "reachable": False,
            "seconds": round(t2 - t0, 6),
        }
    candidates = {
        rule: {"lower": _json_num(info["lower"]), "cuts": info["cuts"]}
        for rule, info in result["candidates"].items()
    }
    lower = result["lower"]
    lb = int(ceil(lower))
    upper = int(result["upper"])
    # Independent primal witness check (uses the original Task.closure, not the
    # benchmark's indexed trim).
    witness = result["witness"]
    if witness is None:
        raise AssertionError(f"no feasible witness for {name}:{target}")
    if task.targets & ~task.closure(paid=set(witness)):
        raise AssertionError(f"witness does not reach target for {name}:{target}")
    if sum(task.edges[i][2] for i in witness) != upper:
        raise AssertionError(f"witness cost mismatch for {name}:{target}")
    return {
        "dataset": name,
        "target": target,
        "dr_vertices": vertices,
        "dr_edges": edges,
        "lb_chain": candidates["chain"]["lower"],
        "lb_pack": lb,
        "cuts": result["cuts"],
        "rule": result["rule"],
        "ub": upper,
        "gap": upper - lb,
        "certified": upper == lb,
        "candidates": candidates,
        "seconds": round(t2 - t0, 6),
        "extract_seconds": round(t1 - t0, 6),
        "solve_seconds": round(t2 - t1, 6),
    }


# ---------------------------------------------------------------------------
# Exact residual verification via K&K cutting-plane ILP (HiGHS / SciPy)


def kk_ilp(task, time_limit=120.0):
    """Exact optimum of the K&K cut-covering ILP by iterative cut separation."""
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import csr_matrix

    from scripts.experiments.cut_packing import _Index, _crossing_outside, _forward

    idx = _Index(task)
    n_edges = len(task.edges)
    costs = np.array([float(w) for w in idx.costs])
    rows = []
    t0 = time.perf_counter()
    iterations = 0
    while True:
        if rows:
            data = []
            row_ind = []
            col_ind = []
            for r, cols in enumerate(rows):
                for c in cols:
                    row_ind.append(r)
                    col_ind.append(c)
                    data.append(1.0)
            matrix = csr_matrix((data, (row_ind, col_ind)), shape=(len(rows), n_edges))
            constraints = LinearConstraint(matrix, np.ones(len(rows)), np.full(len(rows), np.inf))
        else:
            constraints = ()
        res = milp(
            c=costs,
            integrality=np.ones(n_edges),
            bounds=Bounds(np.zeros(n_edges), np.ones(n_edges)),
            constraints=constraints,
            options={"time_limit": time_limit, "disp": False},
        )
        if not res.success:
            raise RuntimeError(f"HiGHS failed: {res.message}")
        chosen = 0
        for i, val in enumerate(res.x):
            if val > 0.5:
                chosen |= idx.edge_bits[i]
        iterations += 1
        reached, _ = _forward(idx, idx.zero_mask | chosen)
        if not (idx.targets & ~reached):
            selected = [i for i in range(n_edges) if chosen & idx.edge_bits[i]]
            value = sum(idx.costs[i] for i in selected)
            return {
                "opt": int(value),
                "objective": float(res.fun),
                "iterations": iterations,
                "seconds": round(time.perf_counter() - t0, 4),
                "selected": selected,
            }
        outside = idx.domain & ~reached
        incoming = _crossing_outside(idx, outside)
        if not incoming:
            raise RuntimeError("Infeasible cut separation despite reachable instance")
        key = tuple(incoming)
        if key in rows:
            raise RuntimeError("Repeated violated cut")
        rows.append(key)
        if iterations > 20000:
            raise RuntimeError("Too many ILP cut iterations")


def cut_lp_value(task, time_limit=120.0, tol=1e-6, max_iterations=2000):
    """Exact full cut-LP value by constraint generation with MILP separation.

    The primal LP is min c*x s.t. sum_{e crossing X} x_e >= 1 over all source
    sides X. Separation is NP-hard for directed hypergraphs, so for the small
    residual instances we solve it exactly as a binary MILP (variables for the
    side and for crossing indicators). Returns (value, iterations, seconds).
    """
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, linprog, milp
    from scipy.sparse import csr_matrix

    from scripts.experiments.cut_packing import _Index, _crossing_outside
    from scripts.experiments.cut_packing import _crossing_scan

    idx = _Index(task)
    n_edges = len(task.edges)
    domain_vertices = [v.bit_length() - 1 for v in bits(idx.domain)]
    local = {v: j for j, v in enumerate(domain_vertices)}
    n_vertices = len(domain_vertices)
    sources_idx = [local[v.bit_length() - 1] for v in bits(idx.sources)]
    targets_idx = [local[v.bit_length() - 1] for v in bits(idx.targets)]
    edge_tails = [
        [local[v.bit_length() - 1] for v in bits(t)] for t in idx.tails
    ]
    edge_heads = [
        [local[v.bit_length() - 1] for v in bits(h)] for h in idx.heads
    ]
    costs = np.array([float(w) for w in idx.costs])
    rows = []
    t0 = time.perf_counter()
    primal_x = np.zeros(n_edges)
    for iteration in range(1, max_iterations + 1):
        if rows:
            data = []
            row_ind = []
            col_ind = []
            for r, cols in enumerate(rows):
                for c in cols:
                    row_ind.append(r)
                    col_ind.append(c)
                    data.append(1.0)
            A = csr_matrix((data, (row_ind, col_ind)), shape=(len(rows), n_edges))
            res = linprog(
                c=costs,
                A_ub=-A,
                b_ub=-np.ones(len(rows)),
                bounds=[(0, 1)] * n_edges,
                method="highs",
            )
        else:
            res = linprog(c=costs, bounds=[(0, 1)] * n_edges, method="highs")
        if not res.success:
            raise RuntimeError(f"Primal LP failed: {res.message}")
        x = res.x
        # Separation MILP: variables = [side x_v (binary); b_e; z_e]
        n_vars = n_vertices + 2 * n_edges
        obj = np.zeros(n_vars)
        for i in range(n_edges):
            # Separation minimizes the cut constraint LHS sum_{e crossing} x_e.
            obj[n_vertices + n_edges + i] = x[i]
        integrality = np.zeros(n_vars)
        integrality[:n_vertices] = 1
        lower = np.zeros(n_vars)
        upper = np.ones(n_vars)
        for j in sources_idx:
            lower[j] = upper[j] = 1.0
        # b_e >= 1 - x_h  =>  b_e + x_h >= 1
        # z_e >= b_e - sum_{v in tail}(1-x_v) => z_e - b_e - sum x_v >= -|tail|
        a_rows = []
        lb = []
        ub = []
        # Cut validity requires S subset X and T not subset X, i.e. at least
        # one target outside X: sum_{t in T} x_t <= |T| - 1.
        if targets_idx:
            a_rows.append(tuple((j, -1.0) for j in targets_idx))
            lb.append(-float(len(targets_idx) - 1))
            ub.append(np.inf)
        for i in range(n_edges):
            b_i = n_vertices + i
            z_i = n_vertices + n_edges + i
            for h in edge_heads[i]:
                a_rows.append(((h, 1.0), (b_i, 1.0)))
                lb.append(1.0)
                ub.append(np.inf)
            coeffs = [(z_i, 1.0), (b_i, -1.0)]
            for v in edge_tails[i]:
                coeffs.append((v, -1.0))
            a_rows.append(tuple(coeffs))
            lb.append(-float(len(edge_tails[i])))
            ub.append(np.inf)
        if a_rows:
            r_ind = []
            c_ind = []
            vals = []
            for r, terms in enumerate(a_rows):
                for col, val in terms:
                    r_ind.append(r)
                    c_ind.append(col)
                    vals.append(val)
            mat = csr_matrix((vals, (r_ind, c_ind)), shape=(len(a_rows), n_vars))
            constraints = LinearConstraint(mat, np.array(lb), np.array(ub))
        else:
            constraints = ()
        sep = milp(
            c=obj,
            integrality=integrality,
            bounds=Bounds(lower, upper),
            constraints=constraints,
            options={"time_limit": time_limit, "disp": False},
        )
        if not sep.success:
            raise RuntimeError(f"Separation MILP failed: {sep.message}")
        min_cut = float(sep.fun)
        if min_cut >= 1.0 - tol:
            return {
                "lp_value": float(res.fun),
                "iterations": iteration,
                "seconds": round(time.perf_counter() - t0, 4),
            }
        side = 0
        for j in range(n_vertices):
            if sep.x[j] > 0.5:
                side |= 1 << domain_vertices[j]
        crossing = _crossing_scan(task, side)
        value = float(sum(x[i] for i in crossing))
        if not crossing or value >= 1.0 - tol:
            raise RuntimeError("Separation MILP returned a non-violated cut")
        key = tuple(crossing)
        if key in rows:
            raise RuntimeError("Repeated violated LP cut")
        rows.append(key)
    raise RuntimeError("Too many LP cut iterations")


def attach_residual_analysis(rows, datasets, *, do_lp=False, time_limit=120.0,
                             seeds=(0, 1, 2), n_orders=8):
    """Close base residuals with multi-cut packings, then exact K&K ILP if any.

    Each base residual instance is re-solved with a fractional simultaneous
    ascent over several blocking priority orders per round (`multi_cut_packing`)
    and an independent `check` + `Task.closure` verification of both sides.
    Only if that still leaves a gap do we invoke the K&K cutting-plane ILP (and
    optionally the full cut-LP diagnostic).
    """
    by_ds = defaultdict(list)
    for row in rows:
        if row.get("reachable", True) and row["gap"] > 0:
            by_ds[row["dataset"]].append(row)
    residual = []
    for name, items in by_ds.items():
        ds = datasets[name]
        for row in items:
            task, vertices, edges = extract_task(ds, row["target"])
            assert vertices == row["dr_vertices"] and edges == row["dr_edges"]
            idx = _Index(task)
            multi = multi_cut_packing(task, seeds=seeds, n_orders=n_orders,
                                      _index=idx)
            verified_lower, _ = check(task, multi["packing"])
            enhanced_lb = int(ceil(verified_lower))
            witness = multi["witness"]
            assert witness is not None
            if task.targets & ~task.closure(paid=set(witness)):
                raise AssertionError("multi-cut witness does not reach target")
            enhanced_ub = int(sum(idx.costs[i] for i in witness))
            assert enhanced_ub == multi["upper"]
            assert enhanced_lb <= enhanced_ub
            enhanced_certified = enhanced_lb == enhanced_ub
            analysis = {
                "dataset": name,
                "target": row["target"],
                "dr_edges": row["dr_edges"],
                "dr_vertices": row["dr_vertices"],
                "lb_chain": row["lb_chain"],
                "base_lb_pack": row["lb_pack"],
                "base_ub": row["ub"],
                "base_cuts": row["cuts"],
                "base_rule": row["rule"],
                "enhanced_lb": enhanced_lb,
                "enhanced_ub": enhanced_ub,
                "enhanced_cuts": multi["cuts"],
                "enhanced_seed": multi["seed"],
                "enhanced_n_orders": n_orders,
                "enhanced_certified": enhanced_certified,
            }
            row["enhanced_lb"] = enhanced_lb
            row["enhanced_ub"] = enhanced_ub
            row["enhanced_cuts"] = multi["cuts"]
            row["enhanced_seed"] = multi["seed"]
            row["enhanced_certified"] = enhanced_certified
            if enhanced_certified:
                opt = enhanced_ub
                row["final_opt"] = opt
                row["resolved_by"] = "multi_cut_packing"
                causes = []
                if row["lb_pack"] < opt:
                    causes.append("base_packing_below_OPT")
                if row["ub"] > opt:
                    causes.append("base_trim_witness_above_OPT")
                analysis["final_opt"] = opt
                analysis["resolved_by"] = "multi_cut_packing"
                analysis["cause"] = "+".join(causes) if causes else "base_gap"
                analysis["ilp_opt"] = None
            else:
                ilp = kk_ilp(task, time_limit=time_limit)
                assert row["lb_pack"] <= ilp["opt"] <= row["ub"], (row, ilp)
                opt = ilp["opt"]
                row["ilp_opt"] = opt
                row["ilp_iterations"] = ilp["iterations"]
                row["final_opt"] = opt
                row["resolved_by"] = "kk_ilp"
                analysis.update({
                    "final_opt": opt,
                    "resolved_by": "kk_ilp",
                    "ilp_opt": opt,
                    "ilp_iterations": ilp["iterations"],
                    "ilp_seconds": ilp["seconds"],
                    "gap_after_ilp": opt - row["lb_pack"],
                })
                if do_lp:
                    try:
                        lp = cut_lp_value(task, time_limit=time_limit)
                        lp_val = lp["lp_value"]
                        analysis.update({
                            "cut_lp": lp_val,
                            "cut_lp_iterations": lp["iterations"],
                            "cut_lp_seconds": lp["seconds"],
                            "cut_lp_floor_gap": round(lp_val - row["lb_pack"], 6),
                            "integrality_gap": round(opt - lp_val, 6),
                            "lp_rounding_matches_opt": ceil(lp_val - 1e-7) == opt,
                        })
                        row["cut_lp"] = lp_val
                        row["integrality_gap"] = analysis["integrality_gap"]
                    except Exception as exc:  # pragma: no cover - diagnostic fallback
                        analysis["cut_lp_error"] = str(exc)
                analysis["cause"] = "unresolved_after_multi_cut"
            residual.append(analysis)
    residual.sort(key=lambda r: (r["dataset"], r["target"]))
    return residual


# ---------------------------------------------------------------------------
# Compact summaries and Lean certificate export


BUCKETS = [(1, 1), (2, 5), (6, 10), (11, 50), (51, 500),
           (501, 1500), (1501, 10 ** 9)]


def bucket_range(edges):
    for lo, hi in BUCKETS:
        if lo <= edges <= hi:
            return lo, hi
    return BUCKETS[-1]


def bucket_name(lo, hi):
    return f"{lo}" if lo == hi else (f"{lo}+" if hi >= 10 ** 9 else f"{lo}-{hi}")


def _mean(values):
    return round(sum(values) / len(values), 4) if values else None


def _final_opt(row):
    if row.get("certified"):
        return row["ub"]
    if row.get("enhanced_certified"):
        return row["enhanced_ub"]
    if row.get("final_opt") is not None:
        return row["final_opt"]
    if row.get("ilp_opt") is not None:
        return row["ilp_opt"]
    return None


def summarize_dataset(name, rows, residual):
    rows = sorted(rows, key=lambda r: r["target"])
    res_by_target = {r["target"]: r for r in residual if r["dataset"] == name}
    totals = {
        "targets": len(rows),
        "infeasible_or_unreachable": sum(1 for r in rows if not r.get("reachable", True)),
        "sum_dr_edges": sum(r["dr_edges"] for r in rows),
        "sum_dr_vertices": sum(r["dr_vertices"] for r in rows),
        "sum_lb_chain": sum(r["lb_chain"] for r in rows),
        "sum_lb_pack": sum(r["lb_pack"] for r in rows),
        "sum_ub": sum(r["ub"] for r in rows),
        "pack_certified_exact": sum(1 for r in rows if r["certified"]),
        "base_residual_gap": sum(1 for r in rows if not r["certified"]),
        "enhanced_certified_exact": sum(
            1 for r in rows if r["certified"] or r.get("enhanced_certified")),
        "residual_after_enhanced": sum(
            1 for r in rows if not r["certified"] and not r.get("enhanced_certified")),
        "pack_strictly_above_chain": sum(1 for r in rows if r["lb_pack"] > r["lb_chain"]),
        "enhanced_strictly_above_chain": sum(
            1 for r in rows
            if max(r["lb_pack"], r.get("enhanced_lb", r["lb_pack"])) > r["lb_chain"]),
        "pack_total_gain_over_chain": sum(r["lb_pack"] - r["lb_chain"] for r in rows),
        "pack_max_gain_over_chain": max((r["lb_pack"] - r["lb_chain"] for r in rows), default=0),
        "avg_cuts_best_packing": _mean([r["cuts"] for r in rows]),
        "max_cuts_best_packing": max((r["cuts"] for r in rows), default=0),
        "avg_seconds": _mean([r["seconds"] for r in rows]),
        "total_seconds": round(sum(r["seconds"] for r in rows), 2),
    }
    rule_best = Counter()
    rule_strict_wins = Counter()
    order = ["chain", "simultaneous", "far", "near", "first"]
    for r in rows:
        cand = r["candidates"]
        best = max(v["lower"] for v in cand.values())
        for rule, info in cand.items():
            if info["lower"] == best:
                rule_best[rule] += 1
        running = None
        for rule in order:
            val = cand[rule]["lower"]
            if running is None or val > running:
                running = val
                rule_strict_wins[rule] += 1
    totals["rule_attains_best"] = {rule: rule_best.get(rule, 0) for rule in order}
    totals["rule_strictly_improves_prefix"] = {
        rule: rule_strict_wins.get(rule, 0) for rule in order}
    opt_values = [(r, _final_opt(r)) for r in rows]
    totals["chain_equals_opt"] = sum(
        1 for r, opt in opt_values if opt is not None and r["lb_chain"] == opt)
    totals["pack_equals_opt"] = sum(
        1 for r, opt in opt_values if opt is not None and r["lb_pack"] == opt)
    totals["known_opt"] = sum(1 for _, opt in opt_values if opt is not None)
    totals["chain_total_shortfall_vs_opt"] = sum(
        opt - r["lb_chain"] for r, opt in opt_values if opt is not None)
    totals["pack_total_shortfall_vs_opt"] = sum(
        opt - r["lb_pack"] for r, opt in opt_values if opt is not None)
    totals["sum_opt"] = sum(opt for _, opt in opt_values if opt is not None)
    ratio_chain = [r["lb_chain"] / opt for r, opt in opt_values if opt]
    ratio_pack = [r["lb_pack"] / opt for r, opt in opt_values if opt]
    totals["avg_ratio_lb_chain_over_opt"] = _mean(ratio_chain)
    totals["avg_ratio_lb_pack_over_opt"] = _mean(ratio_pack)
    totals["min_ratio_lb_chain_over_opt"] = round(min(ratio_chain), 4) if ratio_chain else None
    totals["min_ratio_lb_pack_over_opt"] = round(min(ratio_pack), 4) if ratio_pack else None
    totals["max_ratio_improvement_pack_over_chain"] = (
        round(max((r["lb_pack"] / opt - r["lb_chain"] / opt)
                  for r, opt in opt_values if opt), 4)
        if ratio_chain else None)
    totals["residual_causes"] = dict(Counter(
        r.get("cause", "unresolved") for r in residual if r["dataset"] == name))
    buckets = []
    for lo, hi in BUCKETS:
        group = [(r, opt) for r, opt in opt_values
                 if bucket_range(r["dr_edges"]) == (lo, hi)]
        if not group:
            continue
        rows_g = [r for r, _ in group]
        ratio_c = [r["lb_chain"] / opt for r, opt in group if opt]
        ratio_p = [r["lb_pack"] / opt for r, opt in group if opt]
        buckets.append({
            "bucket": bucket_name(lo, hi),
            "range": [lo, hi if hi < 10 ** 9 else None],
            "count": len(group),
            "sum_dr_edges": sum(r["dr_edges"] for r in rows_g),
            "pack_certified_exact": sum(1 for r in rows_g if r["certified"]),
            "enhanced_certified_exact": sum(
                1 for r in rows_g if r["certified"] or r.get("enhanced_certified")),
            "residual_after_enhanced": sum(
                1 for r in rows_g
                if not r["certified"] and not r.get("enhanced_certified")),
            "pack_strictly_above_chain": sum(
                1 for r in rows_g if r["lb_pack"] > r["lb_chain"]),
            "chain_equals_opt": sum(1 for r, opt in group
                                    if opt is not None and r["lb_chain"] == opt),
            "pack_equals_opt": sum(1 for r, opt in group
                                   if opt is not None and r["lb_pack"] == opt),
            "avg_ratio_lb_chain_over_opt": _mean(ratio_c),
            "avg_ratio_lb_pack_over_opt": _mean(ratio_p),
            "avg_cuts": _mean([r["cuts"] for r in rows_g]),
            "max_cuts": max((r["cuts"] for r in rows_g), default=0),
        })
    # Representative examples where non-nested packing strictly beats chain
    # and is certified exact (base certificate).
    examples = sorted(
        (r for r in rows if r["certified"] and r["lb_pack"] > r["lb_chain"]),
        key=lambda r: (-(r["lb_pack"] - r["lb_chain"]), -r["dr_edges"], r["target"]),
    )[:10]
    example_payload = [{
        "dataset": name,
        "target": r["target"],
        "dr_vertices": r["dr_vertices"],
        "dr_edges": r["dr_edges"],
        "lb_chain": r["lb_chain"],
        "lb_pack": r["lb_pack"],
        "ub": r["ub"],
        "cuts": r["cuts"],
        "rule": r["rule"],
        "candidates": r["candidates"],
    } for r in examples]
    # Metadata comparison: landing metadata used backward closure over all
    # hyperedges, while the smoke table and this benchmark restrict backward
    # reachability to forward-reachable hyperedges (true double reachability).
    meta_diff = 0
    meta_known = 0
    for r in rows:
        rec = datasets_global[name].target_records.get(r["target"])
        if rec is not None:
            meta_known += 1
            if rec["dr_edges"] != r["dr_edges"]:
                meta_diff += 1
    return {
        "totals": totals,
        "buckets": buckets,
        "residual_instances": [res_by_target[t] for t in sorted(res_by_target)],
        "examples_gain_over_chain": example_payload,
        "metadata_dr_edges": {
            "compared": meta_known,
            "differ_from_extracted": meta_diff,
            "note": "instances.json used backward closure over all hyperedges; "
                    "this benchmark restricts backward reachability to "
                    "forward-reachable hyperedges (matches the lead smoke table).",
        },
    }

datasets_global = {}


# ---------------------------------------------------------------------------
# Lean 4 certificate emission (reuses packing_export.proof)


def emit_lean_certificates(selected_specs, datasets, out_path):
    """Write a Lean file proving optimality of several real-network targets."""
    from scripts.experiments.packing_export import proof

    chunks = [
        "import LeanLab.Verified.CutPacking",
        "open LeanLab LeanLab.DirectedSteiner",
        "set_option maxRecDepth 100000",
        "",
    ]
    manifest = []
    for name, target in selected_specs:
        ds = datasets[name]
        task, vertices, edges = extract_task(ds, target)
        result = evaluate(task)
        if result is None or not result["witness"]:
            raise RuntimeError(f"no certified witness for {name}:{target}")
        if ceil(result["lower"]) != result["upper"]:
            raise RuntimeError("gap did not close")
        ns = f"RealNetwork_{name}_{target}".replace("-", "_")
        chunks.append(f"namespace {ns}\n")
        chunks.append(proof(task, result["packing"], result["witness"]))
        chunks.append(f"\nend {ns}\n")
        manifest.append({
            "dataset": name,
            "target": target,
            "dr_vertices": vertices,
            "dr_edges": edges,
            "lb_chain": _json_num(result["candidates"]["chain"]["lower"]),
            "lb_pack": _json_num(result["lower"]),
            "ub": result["upper"],
            "cuts": result["cuts"],
            "rule": result["rule"],
            "namespace": ns,
        })
    out_path = Path(out_path)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(chunks) + "\n")
    return manifest


def run_lean_check(path):
    proc = subprocess.run(
        ["lake", "env", "lean", str(path)],
        capture_output=True, text=True, check=False,
    )
    return {
        "returncode": proc.returncode,
        "stdout": proc.stdout.strip(),
        "stderr": proc.stderr.strip(),
        "command": f"lake env lean {path}",
    }


# ---------------------------------------------------------------------------


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-dir", default=str(default_data_dir()))
    parser.add_argument("--datasets", nargs="+", default=["nci_pid", "reactome"])
    parser.add_argument("--workers", type=int, default=min(16, os.cpu_count() or 1))
    parser.add_argument("--limit", type=int, default=None,
                        help="Debug: only the first N targets per dataset.")
    parser.add_argument("--full-out", default=".lake/real_network_benchmark_full.json")
    parser.add_argument("--summary-out",
                        default="scripts/experiments/real_network_benchmark_results.json")
    parser.add_argument("--no-ilp", action="store_true",
                        help="Skip residual multi-cut/ILP diagnostics.")
    parser.add_argument("--cut-lp", action="store_true",
                        help="If an ILP fallback is needed, also compute the exact cut LP.")
    parser.add_argument("--ilp-time-limit", type=float, default=120.0)
    parser.add_argument("--emit-lean", default=None,
                        help="Write Lean certificates to this path.")
    parser.add_argument("--lean-targets", nargs="+", default=[],
                        help="dataset:target pairs, e.g. nci_pid:236 nci_pid:709")
    parser.add_argument("--check-lean", action="store_true",
                        help="Run `lake env lean` on the emitted certificate file.")
    args = parser.parse_args(argv)

    data_dir = Path(args.data_dir)
    datasets = {}
    for name in args.datasets:
        datasets[name] = Dataset(name, data_dir)
        _DATASETS[name] = datasets[name]
    datasets_global.clear()
    datasets_global.update(datasets)

    work = []
    for name in args.datasets:
        targets = datasets[name].targets_list()
        if args.limit is not None:
            targets = targets[:args.limit]
        work.extend((name, target) for target in targets)
    print(f"loaded {args.datasets}: {len(work)} target instances; workers={args.workers}")

    rows = []
    t0 = time.perf_counter()
    if args.workers > 1 and len(work) > 1:
        import multiprocessing as mp
        ctx = mp.get_context("fork")
        with ctx.Pool(processes=args.workers) as pool:
            for i, row in enumerate(pool.imap_unordered(solve_one, work, chunksize=4), 1):
                rows.append(row)
                if i % 500 == 0 or i == len(work):
                    print(f"  solved {i}/{len(work)} in {time.perf_counter()-t0:.1f}s",
                          flush=True)
    else:
        for i, item in enumerate(work, 1):
            rows.append(solve_one(item))
            if i % 500 == 0 or i == len(work):
                print(f"  solved {i}/{len(work)} in {time.perf_counter()-t0:.1f}s",
                      flush=True)
    elapsed = time.perf_counter() - t0
    rows.sort(key=lambda r: (r["dataset"], r["target"]))

    residual = []
    if not args.no_ilp:
        residual = attach_residual_analysis(
            rows, datasets, do_lp=args.cut_lp,
            time_limit=args.ilp_time_limit)
        solved = sum(1 for r in residual if r.get("resolved_by") == "multi_cut_packing")
        print(f"residual analyzed: {len(residual)} instances "
              f"(closed by multi-cut packing: {solved})")

    summary = {
        "generated_by": "scripts/experiments/real_network_benchmark.py",
        "protocol": {
            "instance": "single-target doubly-reachable subgraph: forward-reachable "
                        "hyperedges whose head reaches the target through "
                        "forward-reachable hyperedges (backward BFS restricted to "
                        "forward-reachable edges)",
            "source_set": "original in-degree-0 sources present in the subgraph",
            "costs": "unit weights in the input JSON",
            "lb_chain": "threshold / chain potential lower bound (nested cuts)",
            "lb_pack": "ceiling of the best checked packing among chain, "
                       "simultaneous, far, near, first",
            "ub": "minimum cost feasible witness from trim over all candidate packs",
            "certified": "ceil(checked packing value) == ub certifies integer OPT. "
                         "To certify LP equality directly, the unrounded value must match ub.",
            "residual": "base gaps are re-solved with a fractional simultaneous ascent "
                        "over multiple blocking orders per round (seeds 0,1,2; 8 extra "
                        "orders) plus trim; unresolved cases fall back to K&K "
                        "cut-covering ILP (SciPy/HiGHS) and optional exact cut-LP "
                        "separation MILP",
        },
        "elapsed_seconds": round(elapsed, 2),
        "workers": args.workers,
        "datasets": {
            name: summarize_dataset(
                name,
                [r for r in rows if r["dataset"] == name],
                residual,
            )
            for name in args.datasets
        },
    }

    if args.emit_lean:
        specs = []
        for item in args.lean_targets:
            ds_name, target = item.split(":")
            specs.append((ds_name, int(target)))
        if not specs:
            # Default: three small real pathways with LB_pack > LB_chain.
            for name in args.datasets:
                picks = [
                    r for r in rows
                    if r["dataset"] == name and r["certified"]
                    and r["lb_pack"] > r["lb_chain"] and r["dr_edges"] <= 60
                ]
                picks.sort(key=lambda r: (-(r["lb_pack"] - r["lb_chain"]),
                                          r["dr_edges"], r["target"]))
                for r in picks[:2]:
                    specs.append((name, r["target"]))
        manifest = emit_lean_certificates(specs, datasets, args.emit_lean)
        lean_info = {"path": str(args.emit_lean), "certificates": manifest}
        if args.check_lean:
            lean_info["check"] = run_lean_check(args.emit_lean)
        summary["lean_certificates"] = lean_info
        print(f"emitted Lean certificates: {args.emit_lean} ({len(manifest)} targets)")

    full = {
        "protocol": summary["protocol"],
        "elapsed_seconds": summary["elapsed_seconds"],
        "rows": rows,
    }
    Path(args.full_out).parent.mkdir(parents=True, exist_ok=True)
    with open(args.full_out, "w") as fh:
        json.dump(full, fh, separators=(",", ":"))
    Path(args.summary_out).parent.mkdir(parents=True, exist_ok=True)
    with open(args.summary_out, "w") as fh:
        json.dump(summary, fh, indent=2, ensure_ascii=False)
    print(f"wrote full results to {args.full_out}")
    print(f"wrote compact summary to {args.summary_out}")
    for name in args.datasets:
        s = summary["datasets"][name]["totals"]
        print(f"{name}: n={s['targets']} base_certified={s['pack_certified_exact']} "
              f"base_residual={s['base_residual_gap']} "
              f"enhanced_certified={s['enhanced_certified_exact']} "
              f"residual_after_enhanced={s['residual_after_enhanced']} "
              f"pack>chain={s['pack_strictly_above_chain']} "
              f"sum_chain={s['sum_lb_chain']} sum_pack={s['sum_lb_pack']} "
              f"sum_ub={s['sum_ub']} sum_opt={s['sum_opt']}")


if __name__ == "__main__":
    main()
