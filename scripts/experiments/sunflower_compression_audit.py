"""Falsification and real-network audit for the safe sunflower compression.

Route A (lead proposal, after Dot's feedback): compress same-core/same-head
hyperedges {C u P_i -> H} into petals {P_i -> {z}} plus one zero-cost merge
{C u {z} -> H}, preserving OPT.  This is a pre-formalization check:

  1. brute-force OPT before/after safe compression on random small directed
     hypergraphs (cycles, multi-head, zero costs, empty tails allowed);
  2. brute-force full cut LP before/after on tiny instances (all cuts
     enumerated) -- does the compression also preserve the cut LP value?
  3. a concrete counterexample showing that naive petal DELETION (Dot's
     warning) can change feasibility and OPT;
  4. real-network audit on the 650 chain-failing targets and the 532
     mandatory-edge-insufficient hard core: multi-tail edge count and
     tentacle count tau = sum_{|tail|>=2} |tail| before/after iterated safe
     compression, plus OPT preservation checked on the compressed instances
     against the Stage 4B unit-weight OPT;
  5. one greedy round of disjoint safe clusters on the full NCI-PID and
     Reactome graphs, for comparison with the lead's 3-second estimate.

The HiGHS fuzz runs AFTER the worker pool: forking a parent that has already
called HiGHS/OpenMP can deadlock children that later call MILP.

Vertices in the real-network part are bit masks (as in Task).

Run from the repository root:

    python3 -m scripts.experiments.sunflower_compression_audit
"""

from __future__ import annotations

import argparse
import json
import math
import random
import zlib
from collections import Counter, defaultdict
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

from scripts.experiments.cut_packing import _Index, evaluate
from scripts.experiments.random_weight_perturbation import (
    exact_cut_lp_opt, pool_lp_resolve,
)
from scripts.experiments.real_network_benchmark import (
    Dataset, default_data_dir, extract_task,
)
from scripts.experiments.random_weight_split_audit import mandatory_tags
from scripts.steiner_sharing import Task


# ---------------------------------------------------------------------------
# Safe compression on integer tail/head masks


def candidate_clusters(edges):
    """Same-head clusters with a common nonempty core.

    `edges` is a list of (tail_mask, head_mask, cost).  Returns tuples
    (delta_tau, delta_multitail, head, core, edge_indices) for maximal
    clusters {tail_i = core u P_i, same head}; the core is the intersection
    of the cluster's tails.  Candidate cores come from pair intersections
    inside each head group and from tail-minus-one-vertex.
    """
    by_head = defaultdict(list)
    for i, (tail, head, _) in enumerate(edges):
        by_head[head].append(i)
    seen = {}
    for head, idxs in by_head.items():
        if len(idxs) < 2:
            continue
        cores = set()
        if len(idxs) <= 80:
            for a in range(len(idxs)):
                ta = edges[idxs[a]][0]
                for b in range(a + 1, len(idxs)):
                    cores.add(ta & edges[idxs[b]][0])
        for a in idxs:
            ta = edges[a][0]
            m = ta
            while m:
                bit = m & -m
                m ^= bit
                if ta.bit_count() >= 2:
                    cores.add(ta ^ bit)
        for cand in cores:
            if not cand:
                continue
            cluster = [i for i in idxs if (edges[i][0] & cand) == cand]
            if len(cluster) < 2:
                continue
            core = edges[cluster[0]][0]
            for i in cluster[1:]:
                core &= edges[i][0]
            key = (head, core)
            if key in seen:
                continue
            multi_old = [i for i in cluster if edges[i][0].bit_count() >= 2]
            tau_old = sum(edges[i][0].bit_count() for i in multi_old)
            new_tails = [edges[i][0] & ~core for i in cluster]
            tau_new = ((core.bit_count() + 1) if core.bit_count() >= 1 else 0)
            tau_new += sum(pt.bit_count() for pt in new_tails
                           if pt.bit_count() >= 2)
            multi_new = (1 if core.bit_count() >= 1 else 0) + sum(
                1 for pt in new_tails if pt.bit_count() >= 2)
            delta_tau = tau_old - tau_new
            delta_multi = len(multi_old) - multi_new
            if delta_tau > 0 or delta_multi > 0:
                seen[key] = (delta_tau, delta_multi, head, core,
                             tuple(cluster))
    return list(seen.values())


def apply_clusters(sources, targets, edges, V, chosen):
    """Apply disjoint clusters simultaneously, each with a fresh vertex z."""
    removed = set()
    petals = []
    merges = []
    for _dtau, _dmulti, head, core, cluster in chosen:
        z = 1 << V
        V += 1
        petal_cost = {}
        for i in cluster:
            p = edges[i][0] & ~core
            w = edges[i][2]
            if p not in petal_cost or w < petal_cost[p]:
                petal_cost[p] = w
        for p, w in petal_cost.items():
            petals.append((p, z, w))
        merges.append((core | z, head, 0))
        removed.update(cluster)
    new_edges = [e for i, e in enumerate(edges) if i not in removed]
    new_edges.extend(petals)
    new_edges.extend(merges)
    return sources, targets, new_edges, V


def compress_iteratively(sources, targets, edges, V, max_rounds=12):
    """Greedy disjoint clustering per round until no tentacle reduction."""
    log = []
    for _rnd in range(max_rounds):
        cands = candidate_clusters(edges)
        cands.sort(key=lambda c: (-c[0], -c[1], -len(c[4])))
        used = set()
        chosen = []
        for cand in cands:
            cluster = cand[4]
            if any(i in used for i in cluster):
                continue
            used.update(cluster)
            chosen.append(cand)
        if not chosen:
            break
        delta = sum(c[0] for c in chosen)
        dmulti = sum(c[1] for c in chosen)
        sources, targets, edges, V = apply_clusters(
            sources, targets, edges, V, chosen)
        log.append({"round": len(log) + 1, "clusters": len(chosen),
                    "successor_clusters": len(cands),
                    "delta_tau": delta, "delta_multitail": dmulti,
                    "V": V, "E": len(edges)})
    return sources, targets, edges, V, log


def graph_stats(edges, V):
    multi = [e for e in edges if e[0].bit_count() >= 2]
    return {
        "V": V,
        "E": len(edges),
        "multitail": len(multi),
        "tau": sum(e[0].bit_count() for e in multi),
        "max_tail": max((e[0].bit_count() for e in edges), default=0),
    }


# ---------------------------------------------------------------------------
# Small-graph exact checks (set-based instances)


def closure(sources, edges, available):
    reached = set(sources)
    changed = True
    while changed:
        changed = False
        for i, (tail, head, _w) in enumerate(edges):
            if (available >> i) & 1 and tail <= reached:
                new = head - reached
                if new:
                    reached |= new
                    changed = True
    return reached


def brute_opt(sources, targets, edges):
    """Exact min cost; None means infeasible."""
    zero_mask = 0
    pos = []
    for i, (_t, _h, w) in enumerate(edges):
        if w == 0:
            zero_mask |= 1 << i
        else:
            pos.append(i)
    best = None
    for sub in range(1 << len(pos)):
        mask = zero_mask
        cost = 0
        for j, i in enumerate(pos):
            if (sub >> j) & 1:
                mask |= 1 << i
                cost += edges[i][2]
        if best is not None and cost >= best:
            continue
        if targets <= closure(sources, edges, mask):
            best = cost
    return best


def cut_lp_small(sources, targets, edges, V):
    """Full cut LP by enumerating all source-containing target-missing cuts."""
    if targets <= sources:
        return 0.0
    cuts = []
    for S in range(1 << V):
        side = {v for v in range(V) if (S >> v) & 1}
        if not sources <= side or targets <= side:
            continue
        crossing = [i for i, (t, h, _w) in enumerate(edges)
                    if t <= side and not h <= side]
        cuts.append(crossing)
    if not cuts:
        return math.inf
    n = len(edges)
    mat = np.zeros((len(cuts), n))
    for r, crossing in enumerate(cuts):
        for i in crossing:
            mat[r, i] = 1.0
    res = linprog(c=np.array([w for _t, _h, w in edges], float),
                  A_ub=-mat, b_ub=-np.ones(len(cuts)),
                  bounds=[(0.0, 1.0)] * n, method="highs")
    if res.status == 2:
        return math.inf
    if not res.success:
        raise RuntimeError(res.message)
    return float(res.fun)


def inst_to_masks(V, sources, targets, edges):
    def mask(s):
        m = 0
        for v in s:
            m |= 1 << v
        return m
    return (mask(sources), mask(targets),
            [(mask(t), mask(h), w) for t, h, w in edges])


def masks_to_inst(sources_mask, targets_mask, edges):
    def verts(m):
        s = set()
        while m:
            b = m & -m
            s.add(b.bit_length() - 1)
            m ^= b
        return frozenset(s)
    V = 0
    for t, h, _w in edges:
        V = max(V, t.bit_length(), h.bit_length())
    V = max(V, sources_mask.bit_length(), targets_mask.bit_length())
    return (V, verts(sources_mask), verts(targets_mask),
            [(verts(t), verts(h), w) for t, h, w in edges])


def fuzz(n_trials=2000, lp_trials=300, seed=20261219):
    rng = random.Random(seed)
    opt_checked = opt_pass = opt_infeasible = 0
    lp_checked = lp_pass = 0
    lp_mismatch = []
    opt_fail = []
    for trial in range(n_trials):
        V = rng.randint(4, 6)
        sources = frozenset(v for v in range(V) if rng.random() < 0.4) or frozenset({0})
        targets = frozenset(v for v in range(V) if rng.random() < 0.4) or frozenset({V - 1})
        E = rng.randint(3, 7)
        edges = []
        for _ in range(E):
            tsize = rng.randint(0, min(3, V))
            hsize = rng.randint(1, min(2, V))
            tail = frozenset(rng.sample(range(V), tsize))
            head = frozenset(rng.sample(range(V), hsize))
            edges.append((tail, head, rng.choice([0, 1, 1, 2, 3, 5])))
        sm, tm, medges = inst_to_masks(V, sources, targets, edges)
        cands = candidate_clusters(medges)
        if not cands:
            continue
        # Pick one maximal cluster uniformly, also sometimes a random subset
        # of its edges (if at least two edges share the core/head).
        dtau, dmulti, head, core, cluster = cands[rng.randrange(len(cands))]
        cluster = list(cluster)
        if rng.random() < 0.5 and len(cluster) > 2:
            k = rng.randint(2, len(cluster))
            cluster = rng.sample(cluster, k)
            # recompute the core for the sampled cluster
            core = medges[cluster[0]][0]
            for i in cluster[1:]:
                core &= medges[i][0]
        before = brute_opt(sources, targets, edges)
        sm2, tm2, medges2, V2 = apply_clusters(
            sm, tm, medges, V, [(dtau, dmulti, head, core, tuple(cluster))])
        V2b, s2, t2, edges2 = masks_to_inst(sm2, tm2, medges2)
        after = brute_opt(s2, t2, edges2)
        opt_checked += 1
        if before is None:
            opt_infeasible += 1
        if before == after:
            opt_pass += 1
        else:
            opt_fail.append({
                "trial": trial, "before": before, "after": after,
                "V": V, "sources": sorted(sources), "targets": sorted(targets),
                "edges": [[sorted(t), sorted(h), w] for t, h, w in edges],
                "core": sorted(b for b in range(V + 1) if (core >> b) & 1),
                "cluster": cluster,
            })
        if trial < lp_trials and len(edges) <= 8:
            lp_before = cut_lp_small(sources, targets, edges, V)
            lp_after = cut_lp_small(s2, t2, edges2, V2b)
            lp_checked += 1
            if (math.isinf(lp_before) and math.isinf(lp_after)) or (
                    math.isfinite(lp_before) and math.isfinite(lp_after)
                    and abs(lp_before - lp_after) <= 1e-7):
                lp_pass += 1
            else:
                lp_mismatch.append({
                    "trial": trial, "before": lp_before, "after": lp_after,
                    "edges": [[sorted(t), sorted(h), w] for t, h, w in edges],
                })
    return {
        "trials": n_trials,
        "clusters_tested": opt_checked,
        "opt_preserved": opt_pass,
        "opt_infeasible_preserved": opt_infeasible,
        "opt_failures": opt_fail[:5],
        "lp_tested": lp_checked,
        "lp_preserved": lp_pass,
        "lp_mismatches": lp_mismatch[:5],
    }


def naive_petal_counterexample():
    """Dot's warning: replacing {C u P_i -> t} by {C -> t} can change OPT."""
    # Case 1: feasibility broken.  s reaches c; a1,a2 unreachable.
    sources = frozenset({0})
    targets = frozenset({3})
    edges = [
        (frozenset({0}), frozenset({1}), 0),   # s -> c
        (frozenset({1, 2}), frozenset({3}), 1),  # {c,a1} -> t
        (frozenset({1, 4}), frozenset({3}), 1),  # {c,a2} -> t
    ]
    old_opt = brute_opt(sources, targets, edges)
    naive = [
        (frozenset({0}), frozenset({1}), 0),
        (frozenset({1}), frozenset({3}), 1),   # core-only edge
    ]
    naive_opt = brute_opt(sources, targets, naive)
    # Case 2: finite OPT changes (a1 reachable, a2 unreachable, costs differ).
    edges2 = [
        (frozenset({0}), frozenset({1}), 0),   # s -> c
        (frozenset({0}), frozenset({2}), 0),   # s -> a1
        (frozenset({1, 2}), frozenset({3}), 10),
        (frozenset({1, 4}), frozenset({3}), 1),  # a2 unreachable
    ]
    old2 = brute_opt(sources, targets, edges2)
    naive2 = [
        (frozenset({0}), frozenset({1}), 0),
        (frozenset({0}), frozenset({2}), 0),
        (frozenset({1}), frozenset({3}), 1),
    ]
    new2 = brute_opt(sources, targets, naive2)
    return {
        "feasibility_case": {"old_opt": old_opt, "naive_core_only_opt": naive_opt},
        "finite_cost_case": {"old_opt": old2, "naive_core_only_opt": new2},
    }


# ---------------------------------------------------------------------------
# Real-network audit

_DS_CACHE = {}


def _get_ds(name, data_dir):
    if name not in _DS_CACHE:
        _DS_CACHE[name] = Dataset(name, data_dir)
    return _DS_CACHE[name]


def solve_task_opt(task):
    """Certified unit-weight OPT of a (possibly compressed) Task."""
    idx = _Index(task)
    res = evaluate(task, _index=idx)
    if res is None or res["witness"] is None:
        return {"status": "no_witness"}
    lb = res["lower"]
    ub = int(res["upper"])
    if lb == ub:
        return {"status": "base", "opt": ub}
    info = pool_lp_resolve(task, idx, ub, seeds=range(12), n_orders=8,
                           sep_rounds=10, sep_tries=4)
    if info["exact_closed"]:
        return {"status": "pool", "opt": int(info["dual_value"])}
    if info["dual_exact"] and info["primal_feasible"] and \
            info["dual_value"] == info["primal_cost"]:
        return {"status": "pool", "opt": int(info["dual_value"])}
    exact = exact_cut_lp_opt(task, idx)
    if exact.get("checked_equal"):
        return {"status": "exact_lp_ilp", "opt": int(exact["exact_opt"])}
    return {"status": "unresolved", "lb": lb, "ub": ub,
            "primal_feasible": info["primal_feasible"],
            "primal_cost": info["primal_cost"]}


def _audit_one(args):
    name, target, unit_opt, data_dir, tag = args
    ds = _get_ds(name, data_dir)
    task, _verts, _edges = extract_task(ds, target)
    V = max([task.sources.bit_length(), task.targets.bit_length()]
            + [max(t.bit_length(), h.bit_length()) for t, h, _ in task.edges])
    before = graph_stats(task.edges, V)
    sm, tm, edges, V2, log = compress_iteratively(
        task.sources, task.targets, list(task.edges), V)
    after = graph_stats(edges, V2)
    ctask = Task(sm, tm, tuple(edges))
    solved = solve_task_opt(ctask)
    ok = solved.get("opt") == unit_opt if solved.get("opt") is not None else None
    return {
        "dataset": name, "target": target, "unit_opt": unit_opt,
        "before": before, "after": after, "rounds": len(log),
        "compressed_opt": solved.get("opt"), "compressed_check": solved["status"],
        "opt_preserved": ok, "mandatory_suffices": bool(tag),
    }


def full_graph_audit(ds):
    """One greedy round of disjoint safe clusters on the full dataset graph."""
    edges = []
    for e in ds.raw_edges:
        t = 0
        for v in e["tail"]:
            t |= 1 << v
        h = 0
        for v in e["head"]:
            h |= 1 << v
        edges.append((t, h, e["w"]))
    multi = sum(1 for t, _h, _w in edges if t.bit_count() >= 2)
    cands = candidate_clusters(edges)
    cands.sort(key=lambda c: (-c[0], -c[1], -len(c[4])))
    used = set()
    chosen = []
    for cand in cands:
        if any(i in used for i in cand[4]):
            continue
        used.update(cand[4])
        chosen.append(cand)
    direct = sum(
        len(c[4]) - 1 for c in chosen
        if c[3].bit_count() >= 1
        and all((edges[i][0] & ~c[3]).bit_count() <= 1 for i in c[4]))
    return {
        "E": len(edges),
        "multitail": multi,
        "candidate_clusters": len(cands),
        "chosen_clusters": len(chosen),
        "cluster_edges": sum(len(c[4]) for c in chosen),
        "repeated_core_tentacles": sum(
            (len(c[4]) - 1) * c[3].bit_count() for c in chosen),
        "delta_tau": sum(c[0] for c in chosen),
        "delta_multitail": sum(c[1] for c in chosen),
        "direct_single_tail_reducible_edges": direct,
    }


def _quantiles(values):
    if not values:
        return None
    vals = sorted(values)
    n = len(vals)

    def pick(q):
        return vals[min(n - 1, int(q * (n - 1)))]

    return {
        "min": vals[0], "p10": pick(0.10), "p25": pick(0.25),
        "median": pick(0.5), "p75": pick(0.75), "p90": pick(0.90),
        "max": vals[-1], "mean": round(sum(vals) / n, 2),
    }


def summarize_audit(rows):
    out = {"instances": len(rows)}
    for key in ("tau", "multitail", "E", "V", "max_tail"):
        out[f"before_{key}"] = _quantiles([r["before"][key] for r in rows])
        out[f"after_{key}"] = _quantiles([r["after"][key] for r in rows])
    out["tau_le_10_before"] = sum(1 for r in rows if r["before"]["tau"] <= 10)
    out["tau_le_10_after"] = sum(1 for r in rows if r["after"]["tau"] <= 10)
    out["tau_le_100_after"] = sum(1 for r in rows if r["after"]["tau"] <= 100)
    out["multitail_le_10_before"] = sum(
        1 for r in rows if r["before"]["multitail"] <= 10)
    out["multitail_le_10_after"] = sum(
        1 for r in rows if r["after"]["multitail"] <= 10)
    out["tau_reduced"] = sum(
        1 for r in rows if r["after"]["tau"] < r["before"]["tau"])
    out["tau_unchanged"] = sum(
        1 for r in rows if r["after"]["tau"] == r["before"]["tau"])
    out["tau_increased"] = sum(
        1 for r in rows if r["after"]["tau"] > r["before"]["tau"])
    out["total_tau_before"] = sum(r["before"]["tau"] for r in rows)
    out["total_tau_after"] = sum(r["after"]["tau"] for r in rows)
    out["total_multitail_before"] = sum(r["before"]["multitail"] for r in rows)
    out["total_multitail_after"] = sum(r["after"]["multitail"] for r in rows)
    checks = [r for r in rows if r["unit_opt"] is not None]
    out["opt_checked"] = len(checks)
    out["opt_preserved"] = sum(1 for r in checks if r["opt_preserved"] is True)
    out["opt_mismatch"] = [
        {"dataset": r["dataset"], "target": r["target"],
         "unit_opt": r["unit_opt"], "compressed_opt": r["compressed_opt"],
         "status": r["compressed_check"]}
        for r in checks if r["opt_preserved"] is False]
    out["opt_unresolved"] = sum(
        1 for r in checks if r["opt_preserved"] is None)
    return out


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-dir", default=str(default_data_dir()))
    parser.add_argument("--selection",
                        default="scripts/experiments/random_weight_selection.json")
    parser.add_argument("--fuzz-trials", type=int, default=40000)
    parser.add_argument("--lp-trials", type=int, default=40000)
    parser.add_argument("--workers", type=int, default=16)
    parser.add_argument("--limit", type=int, default=None)
    parser.add_argument("--out",
                        default="scripts/experiments/sunflower_compression_audit.json")
    parser.add_argument("--full-out",
                        default=".lake/sunflower_compression_full.json")
    args = parser.parse_args(argv)

    with open(args.selection) as fh:
        selection = json.load(fh)["instances"]
    sel_by_ds = defaultdict(list)
    for rec in selection:
        sel_by_ds[rec["dataset"]].append(rec)

    tags = {}
    for name, recs in sel_by_ds.items():
        ds = _get_ds(name, args.data_dir)
        ds_tags = mandatory_tags(ds)
        for rec in recs:
            tags[(name, rec["target"])] = ds_tags[rec["target"]]

    work = []
    for rec in selection:
        key = (rec["dataset"], rec["target"])
        work.append((rec["dataset"], rec["target"], rec["unit_opt"],
                     args.data_dir, tags[key]))
    if args.limit is not None:
        work = work[:args.limit]

    if args.workers > 1 and len(work) > 1:
        import multiprocessing as mp
        ctx = mp.get_context("fork")
        with ctx.Pool(processes=args.workers) as pool:
            results = list(pool.imap_unordered(
                _audit_one_wrapper, work, chunksize=4))
    else:
        results = [_audit_one_wrapper(item) for item in work]

    # Run the HiGHS-based fuzz AFTER the worker pool: forking a parent that has
    # already called HiGHS/OpenMP can deadlock children that later call MILP.
    fuzz_result = fuzz(args.fuzz_trials, args.lp_trials)
    counterexample = naive_petal_counterexample()
    print("fuzz:", {k: fuzz_result[k] for k in (
        "clusters_tested", "opt_preserved", "opt_infeasible_preserved",
        "lp_tested", "lp_preserved")})
    print("naive petal deletion:", counterexample)

    hard = [r for r in results if not r["mandatory_suffices"]]
    soft = [r for r in results if r["mandatory_suffices"]]
    by_ds = {}
    for name in sorted({r["dataset"] for r in results}):
        by_ds[name] = summarize_audit(
            [r for r in results if r["dataset"] == name])
    summary = {
        "generated_by": "scripts/experiments/sunflower_compression_audit.py",
        "full_graph": {
            name: full_graph_audit(_get_ds(name, args.data_dir))
            for name in sorted(sel_by_ds)
        },
        "fuzz": fuzz_result,
        "naive_petal_deletion_counterexample": counterexample,
        "audit": {
            "all_650": summarize_audit(results),
            "hard_core_532": summarize_audit(hard),
            "mandatory_suffices_118": summarize_audit(soft),
            "by_dataset_all_650": by_ds,
            "by_dataset_hard_core": {
                name: summarize_audit(
                    [r for r in hard if r["dataset"] == name])
                for name in sorted({r["dataset"] for r in hard})
            },
        },
        "protocol": {
            "selection": "650 Stage 4B chain-failing targets, split by "
                         "mandatory-edge audit (532 hard + 118 soft)",
            "tau": "sum over edges with |tail|>=2 of |tail|",
            "compression": "greedy disjoint same-head/same-core clusters "
                           "per round, maximal core = intersection of cluster "
                           "tails, fresh z per cluster, max 12 rounds; "
                           "delta_tau>0 or delta_multitail>0 required",
            "opt_check": "run evaluate + cut-pool LP fallback on the "
                         "compressed Task and compare with Stage 4B unit OPT",
        },
    }
    Path(args.out).write_text(json.dumps(summary, indent=2) + "\n")
    Path(args.full_out).parent.mkdir(parents=True, exist_ok=True)
    Path(args.full_out).write_text(json.dumps(
        {"protocol": summary["protocol"], "rows": results}, indent=1) + "\n")
    print(json.dumps({
        "all_650": {k: summary["audit"]["all_650"][k] for k in (
            "instances", "tau_reduced", "tau_unchanged", "tau_increased",
            "opt_checked", "opt_preserved", "opt_mismatch", "opt_unresolved")},
        "hard_core_532": {k: summary["audit"]["hard_core_532"][k] for k in (
            "instances", "tau_reduced", "tau_unchanged", "tau_increased",
            "opt_checked", "opt_preserved", "opt_mismatch", "opt_unresolved",
            "before_tau", "after_tau", "before_multitail", "after_multitail",
            "tau_le_10_before", "tau_le_10_after", "total_tau_before",
            "total_tau_after")},
        "by_dataset_hard_core": {
            name: {k: v[k] for k in (
                "instances", "before_tau", "after_tau",
                "before_multitail", "after_multitail",
                "tau_le_10_before", "tau_le_10_after",
                "opt_preserved", "opt_mismatch", "opt_unresolved")}
            for name, v in summary["audit"]["by_dataset_hard_core"].items()},
    }, indent=2))
    print(f"wrote {args.out} and {args.full_out}")


def _audit_one_wrapper(item):
    return _audit_one(item)


if __name__ == "__main__":
    main()
