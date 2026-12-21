"""Stage 4C / A3: real-network audit of safe compression (factorCore + Dominates).

Implements, in Python, the two OPT-preserving reductions of
`LeanLab/Lemmas/SunflowerCompression.lean`:

  * `factorCore`: for a set B of hyperarcs with common head H and a common
    core C (C subset of tail e for every e in B), introduce a fresh vertex z;
    each e in B becomes the petal arc (tail e \\ C) -> {z} with its original
    weight, and one zero-cost join arc C u {z} -> H is added.
    Task note: groups only contain multi-tail edges (|tail| >= 2) with
    (|B| - 1) * |C| >= 2, so the guaranteed net tentacle reduction
    (|B| - 1) * |C| - 1 is at least 1.
  * `Dominates`: e2 dominates e1 if e2 != e1, head e1 subset head e2,
    w(e2) <= w(e1), and every input of e2 is required by some input of e1,
    where `Requires u v` means every edge set reaching u also reaches v,
    computed via `v in sources or u not in closure(edges avoiding v)`.

Deliverables:
  1. fuzz over tiny random hypergraphs (cycles, multi-heads, arbitrary
     nonnegative weights) comparing brute-force OPT before/after iterative
     factorCore + Dominates, plus Dot's petal-deletion counterexample;
  2. real-network compression of all 4,834 reachable targets (532
     mandatory-edge-insufficient hard core highlighted): |E|, |M|, tau before
     and after, low-tentacle buckets, OPT equality via nested-cut/pool-LP
     ascent against the archived Stage 4B OPT;
  3. a low-tentacle exact prototype following the TentacleFPT schedule
     decomposition on small real instances (|M| <= 8 or tau <= 16).
"""

from __future__ import annotations

import argparse
import json
import math
import random
import time
import zlib
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

from scripts.experiments.cut_packing import _Index, evaluate
from scripts.experiments.real_network_benchmark import (
    Dataset, default_data_dir, extract_task,
)
from scripts.experiments.random_weight_perturbation import (
    exact_cut_lp_opt, pool_lp_resolve,
)
from scripts.experiments.random_weight_split_audit import mandatory_tags
from scripts.steiner_sharing import Task

_DS_CACHE = {}


def _get_ds(name, data_dir):
    if name not in _DS_CACHE:
        _DS_CACHE[name] = Dataset(name, data_dir)
    return _DS_CACHE[name]


# ---------------------------------------------------------------------------
# Bit-mask helpers (vertices are singleton bit masks, as in Task)


def bit_list(mask):
    out = []
    while mask:
        b = mask & -mask
        out.append(b)
        mask ^= b
    return out


def graph_stats(edges, V):
    multi = [e for e in edges if e[0].bit_count() >= 2]
    return {
        "V": V,
        "E": len(edges),
        "M": len(multi),
        "tau": sum(e[0].bit_count() for e in multi),
        "max_tail": max((e[0].bit_count() for e in edges), default=0),
    }


def reach_mask(edges, sources, forbidden_head=0):
    """Forward closure using edges whose head does not meet forbidden_head."""
    reached = sources
    changed = True
    while changed:
        changed = False
        for tail, head, _w in edges:
            if head & forbidden_head:
                continue
            if (tail & ~reached) == 0:
                new = head & ~reached
                if new:
                    reached |= new
                    changed = True
    return reached


class RequiresOracle:
    """`Requires u v` = every feasible selection reaching u also reaches v.

    Lean fact: `Requires u v <-> v in sources or u not in closure(avoiding v)`,
    where `avoiding v` deletes every arc whose head contains v.
    """

    def __init__(self, edges, sources):
        self.edges = edges
        self.sources = sources
        self._cache = {}

    def closure_avoiding(self, v):
        cv = self._cache.get(v)
        if cv is None:
            cv = reach_mask(self.edges, self.sources, forbidden_head=v)
            self._cache[v] = cv
        return cv

    def requires(self, u, v):
        if v & self.sources:
            return True
        return not (u & self.closure_avoiding(v))


# ---------------------------------------------------------------------------
# factorCore


def _closed_cores(tails):
    """All intersections of subsets of `tails` (closed under pairwise &)."""
    cores = set(tails)
    changed = True
    while changed:
        changed = False
        cur = list(cores)
        for i in range(len(cur)):
            ti = cur[i]
            for j in range(i + 1, len(cur)):
                c = ti & cur[j]
                if c and c not in cores:
                    cores.add(c)
                    changed = True
    return cores


def factor_candidates(edges):
    """Valid factorCore groups (all multi-tail, common head, (g-1)|C| >= 2).

    Returns tuples (exact_delta_tau, bound_delta_tau, delta_multi, head, core,
    group_indices) with core = intersection of the group's tails.
    """
    by_head = defaultdict(list)
    for i, (tail, head, _w) in enumerate(edges):
        if tail.bit_count() >= 2:
            by_head[head].append(i)
    out = []
    for head, idxs in by_head.items():
        if len(idxs) < 2:
            continue
        tails = [edges[i][0] for i in idxs]
        cores = _closed_cores(tails)
        for core in cores:
            if not core:
                continue
            group = tuple(i for i in idxs if (edges[i][0] & core) == core)
            g = len(group)
            if g < 2:
                continue
            # core must be the exact intersection of the group's tails
            inter = edges[group[0]][0]
            for i in group[1:]:
                inter &= edges[i][0]
            if inter != core:
                continue
            c_size = core.bit_count()
            if (g - 1) * c_size < 2:
                continue
            old_tau = sum(edges[i][0].bit_count() for i in group)
            new_tau = c_size + 1  # join arc C u {z} -> H (C nonempty)
            new_multi = 1
            for i in group:
                petal = edges[i][0] & ~core
                if petal.bit_count() >= 2:
                    new_tau += petal.bit_count()
                    new_multi += 1
            delta_tau = old_tau - new_tau
            delta_multi = g - new_multi
            bound = (g - 1) * c_size - 1
            if delta_tau > 0 and delta_multi > 0:
                out.append((delta_tau, bound, delta_multi, head, core, group))
    return out


def apply_factor_groups(edges, V, groups):
    """Apply disjoint factorCore groups simultaneously with fresh vertices."""
    removed = set()
    new_edges = []
    for _dt, _bound, _dm, head, core, group in groups:
        z = 1 << V
        V += 1
        for i in group:
            tail, _h, w = edges[i]
            new_edges.append((tail & ~core, z, w))
            removed.add(i)
        new_edges.append((core | z, head, 0))
    kept = [e for i, e in enumerate(edges) if i not in removed]
    return kept + new_edges, V


def select_factor_groups(edges):
    """Greedy disjoint selection by exact tentacle reduction."""
    cands = factor_candidates(edges)
    cands.sort(key=lambda c: (-c[0], -c[1], -len(c[5]), c[4], c[3]))
    used = set()
    chosen = []
    for cand in cands:
        group = cand[5]
        if any(i in used for i in group):
            continue
        used.update(group)
        chosen.append(cand)
    return chosen


# ---------------------------------------------------------------------------
# Dominates deletion


def _dominates(e2, e1, edges, sources, oracle):
    t2, h2, w2 = edges[e2]
    t1, h1, w1 = edges[e1]
    if e2 == e1:
        return False
    if h1 & ~h2:
        return False
    if w2 > w1:
        return False
    if t1 == 0:
        # need an input u in tail e1 for every input of e2
        return t2 == 0
    missing = t2 & ~t1
    if not missing:
        # u = v gives Requires v v
        return True
    for v in bit_list(missing):
        if v & sources:
            continue
        cv = oracle.closure_avoiding(v)
        if not (t1 & ~cv):
            return False
    return True


def dominance_pass(edges, sources, max_passes=8):
    """Delete prerequisite-dominated edges until no more deletion (or cap)."""
    deleted_total = 0
    tail_inclusion_deleted = 0
    prerequisite_deleted = 0
    for _pass in range(max_passes):
        n = len(edges)
        if n < 2:
            break
        oracle = RequiresOracle(edges, sources)
        heads = defaultdict(list)
        for i, (_t, h, _w) in enumerate(edges):
            heads[h].append(i)
        head_masks = list(heads.keys())
        heads_by_vertex = defaultdict(list)
        for h in head_masks:
            for v in bit_list(h):
                heads_by_vertex[v].append(h)
        deleted = set()
        n_pass = 0
        # Process edges in descending weight then index (deterministic).
        order = sorted(range(n), key=lambda i: (-edges[i][2], i))
        for e1 in order:
            if e1 in deleted:
                continue
            t1, h1, w1 = edges[e1]
            if h1 == 0:
                cand_heads = head_masks
            else:
                hs = bit_list(h1)
                cand_heads = heads_by_vertex.get(hs[0], [])
                for v in hs[1:]:
                    other = set(heads_by_vertex.get(v, []))
                    cand_heads = [h for h in cand_heads if h in other]
            found = None
            for h2 in cand_heads:
                if h1 & ~h2:
                    continue
                for e2 in heads[h2]:
                    if e2 == e1 or e2 in deleted:
                        continue
                    if edges[e2][2] > w1:
                        continue
                    if _dominates(e2, e1, edges, sources, oracle):
                        found = e2
                        break
                if found is not None:
                    break
            if found is not None:
                t2 = edges[found][0]
                if (t2 & ~t1) == 0:
                    tail_inclusion_deleted += 1
                else:
                    prerequisite_deleted += 1
                deleted.add(e1)
                n_pass += 1
        if n_pass == 0:
            break
        edges = [e for i, e in enumerate(edges) if i not in deleted]
        deleted_total += n_pass
    return edges, {
        "deleted": deleted_total,
        "tail_inclusion": tail_inclusion_deleted,
        "prerequisite": prerequisite_deleted,
    }


# ---------------------------------------------------------------------------
# Iterated compression


def compress_iteratively(sources, targets, edges, V, max_outer=20,
                         max_factor_rounds=12, max_dominance_passes=8):
    """Alternate factorCore rounds and Dominates passes until stable."""
    edges = list(edges)
    log = []
    fc_groups_total = 0
    fc_edges_total = 0
    fc_delta_tau_total = 0
    fc_bound_total = 0
    dom_total = 0
    dom_tail = 0
    dom_prereq = 0
    for outer in range(max_outer):
        changed = False
        for fr in range(max_factor_rounds):
            groups = select_factor_groups(edges)
            if not groups:
                break
            dt = sum(g[0] for g in groups)
            bound = sum(g[1] for g in groups)
            n_edges = sum(len(g[5]) for g in groups)
            edges, V = apply_factor_groups(edges, V, groups)
            fc_groups_total += len(groups)
            fc_edges_total += n_edges
            fc_delta_tau_total += dt
            fc_bound_total += bound
            changed = True
            log.append({
                "outer": outer, "step": "factorCore", "subround": fr,
                "groups": len(groups), "group_edges": n_edges,
                "exact_delta_tau": dt, "bound_delta_tau": bound,
                "V": V, "E": len(edges),
            })
        edges, dinfo = dominance_pass(
            edges, sources, max_passes=max_dominance_passes)
        if dinfo["deleted"]:
            changed = True
            dom_total += dinfo["deleted"]
            dom_tail += dinfo["tail_inclusion"]
            dom_prereq += dinfo["prerequisite"]
            log.append({
                "outer": outer, "step": "dominance", **dinfo,
                "V": V, "E": len(edges),
            })
        if not changed:
            break
    return sources, targets, edges, V, {
        "rounds": len(log),
        "factor_groups": fc_groups_total,
        "factor_edges": fc_edges_total,
        "factor_exact_delta_tau": fc_delta_tau_total,
        "factor_bound_delta_tau": fc_bound_total,
        "dominance_deleted": dom_total,
        "dominance_tail_inclusion": dom_tail,
        "dominance_prerequisite": dom_prereq,
        "log": log,
    }


# ---------------------------------------------------------------------------
# Tiny-instance exact fuzz


def brute_opt(sources, targets, edges):
    """Exact min cost over all edge subsets; None means infeasible."""
    m = len(edges)
    best = None
    for mask in range(1 << m):
        reached = sources
        changed = True
        while changed:
            changed = False
            for i, (tail, head, _w) in enumerate(edges):
                if (mask >> i) & 1 and (tail & ~reached) == 0:
                    new = head & ~reached
                    if new:
                        reached |= new
                        changed = True
        if targets & ~reached:
            continue
        cost = sum(edges[i][2] for i in range(m) if (mask >> i) & 1)
        if best is None or cost < best:
            best = cost
    return best


def exhaustive_requires(edges, sources, V):
    """Requires(u, v) by quantifying over all edge subsets (tiny instances)."""
    reaches = []
    for mask in range(1 << len(edges)):
        reached = sources
        changed = True
        while changed:
            changed = False
            for i, (tail, head, _w) in enumerate(edges):
                if (mask >> i) & 1 and (tail & ~reached) == 0:
                    new = head & ~reached
                    if new:
                        reached |= new
                        changed = True
        reaches.append(reached)
    out = {}
    for u in range(V):
        um = 1 << u
        for v in range(V):
            vm = 1 << v
            out[(um, vm)] = all((not (r & um)) or (r & vm) for r in reaches)
    return out


def has_cycle(edges, V):
    adj = [set() for _ in range(V)]
    indeg = [0] * V
    for tail, head, _w in edges:
        for u in bit_list(tail):
            for v in bit_list(head):
                a = u.bit_length() - 1
                b = v.bit_length() - 1
                if b not in adj[a]:
                    adj[a].add(b)
                    indeg[b] += 1
    stack = [i for i in range(V) if indeg[i] == 0]
    seen = 0
    while stack:
        a = stack.pop()
        seen += 1
        for b in adj[a]:
            indeg[b] -= 1
            if indeg[b] == 0:
                stack.append(b)
    return seen < V


def random_tiny_instance(rng):
    V = rng.randint(4, 6)
    sources = sum(1 << v for v in range(V) if rng.random() < 0.4) or 1
    targets = sum(1 << v for v in range(V) if rng.random() < 0.35) or (1 << (V - 1))
    edges = []
    for _ in range(rng.randint(2, 4)):
        ts = rng.randint(0, min(2, V))
        hs = rng.randint(1, min(2, V))
        tail = sum(1 << v for v in rng.sample(range(V), ts))
        head = sum(1 << v for v in rng.sample(range(V), hs))
        edges.append((tail, head, rng.choice([0, 1, 1, 2, 3, 5])))
    if rng.random() < 0.7:
        csize = rng.choice([1, 2])
        g = rng.choice([2, 3]) if csize == 2 else 3
        core = sum(1 << v for v in rng.sample(range(V), csize))
        head = sum(1 << v for v in rng.sample(range(V), rng.choice([1, 1, 2])))
        remaining = [v for v in range(V) if not (core >> v) & 1]
        for _ in range(g):
            psize = rng.randint(0, min(2, len(remaining)))
            petal = sum(1 << v for v in rng.sample(remaining, psize))
            edges.append((core | petal, head, rng.choice([0, 1, 2, 3, 5])))
    if rng.random() < 0.6:
        head = sum(1 << v for v in rng.sample(range(V), rng.choice([1, 1, 2])))
        tsize = rng.randint(1, min(3, V))
        tail1 = sum(1 << v for v in rng.sample(range(V), tsize))
        sub = [v for v in range(V) if (tail1 >> v) & 1]
        k = rng.randint(1, len(sub))
        tail2 = sum(1 << v for v in rng.sample(sub, k))
        w1 = rng.choice([1, 2, 3, 5])
        w2 = rng.choice([1, 2, 3, 5])
        if w2 > w1:
            w1, w2 = w2, w1
        edges.append((tail1, head, w1))
        edges.append((tail2, head, w2))
    rng.shuffle(edges)
    edges = edges[:9]
    return sources, targets, edges, V


def dot_counterexample():
    """LeanLab.DirectedSteiner.sunflowerCounterexample, checked by brute force."""
    sources = 1 | 2
    targets = 1 << 3
    e1 = (1 | 2, targets, 1)   # {0,1} -> {3}
    e2 = (1 | 4, targets, 1)   # {0,2} -> {3}
    full = brute_opt(sources, targets, [e1, e2])
    after_delete_e1 = brute_opt(sources, targets, [e2])
    return {
        "instance": {
            "V": 4, "sources": [0, 1], "targets": [3],
            "edges": [[[0, 1], [3], 1], [[0, 2], [3], 1]],
        },
        "opt_full": full,
        "opt_after_deleting_edge_1": after_delete_e1,
        "infeasible_after_delete": after_delete_e1 is None,
    }


def core_only_counterexamples():
    """Replacing {c,a_i}->t by {c}->t can break feasibility or change OPT."""
    sources = 1 << 0
    targets = 1 << 3
    # Case 1: s->c (0), c and c,a2 unreachable -> old infeasible.
    edges1 = [(1, 1 | 2, 0), (1 | 4, targets, 1), (1 | 8, targets, 1)]
    naive1 = [(1, 1 | 2, 0), (1 | 2, targets, 1)]
    # Case 2: s->c, s->a1; cluster {c,a1}->t cost 10, {c,a2}->t cost 1.
    edges2 = [(1, 1 | 2, 0), (1, 1 | 16, 0), (1 | 2 | 16, targets, 10),
              (1 | 2 | 32, targets, 1)]
    naive2 = [(1, 1 | 2, 0), (1, 1 | 16, 0), (1 | 2, targets, 1)]
    return {
        "V": 6,
        "feasibility_case": {
            "old_opt": brute_opt(sources, targets, edges1),
            "core_only_opt": brute_opt(sources, targets, naive1),
        },
        "finite_cost_case": {
            "old_opt": brute_opt(sources, targets, edges2),
            "core_only_opt": brute_opt(sources, targets, naive2),
        },
    }


def fuzz_regression(n_trials=2000, seed=20261221, requires_check_trials=200):
    rng = random.Random(seed)
    opt_ok = 0
    infeasible = 0
    cyclic = 0
    factor_groups = 0
    dominance_deleted = 0
    tail_inclusion = 0
    prerequisite = 0
    failures = []
    req_checked = 0
    req_mismatch = 0
    for trial in range(n_trials):
        sources, targets, edges, V = random_tiny_instance(rng)
        if has_cycle(edges, V):
            cyclic += 1
        if trial < requires_check_trials:
            oracle = RequiresOracle(edges, sources)
            exhaustive = exhaustive_requires(edges, sources, V)
            for (u, v), want in exhaustive.items():
                req_checked += 1
                if oracle.requires(u, v) != want:
                    req_mismatch += 1
        before = brute_opt(sources, targets, edges)
        _sm, _tm, edges2, _V2, info = compress_iteratively(
            sources, targets, edges, V, max_outer=6, max_factor_rounds=6,
            max_dominance_passes=4)
        after = brute_opt(sources, targets, edges2)
        factor_groups += info["factor_groups"]
        dominance_deleted += info["dominance_deleted"]
        tail_inclusion += info["dominance_tail_inclusion"]
        prerequisite += info["dominance_prerequisite"]
        if before is None:
            infeasible += 1
        if before == after:
            opt_ok += 1
        elif len(failures) < 5:
            failures.append({
                "trial": trial, "before": before, "after": after,
                "V": V,
                "sources": [b.bit_length() - 1 for b in bit_list(sources)],
                "targets": [b.bit_length() - 1 for b in bit_list(targets)],
                "edges": [[[b.bit_length() - 1 for b in bit_list(t)],
                           [b.bit_length() - 1 for b in bit_list(h)], w]
                          for t, h, w in edges],
            })
    return {
        "trials": n_trials,
        "cyclic_instances": cyclic,
        "infeasible_instances": infeasible,
        "opt_preserved": opt_ok,
        "opt_failures": failures,
        "factor_groups_applied": factor_groups,
        "dominance_deleted": dominance_deleted,
        "dominance_tail_inclusion": tail_inclusion,
        "dominance_prerequisite": prerequisite,
        "requires_oracle_checked": req_checked,
        "requires_oracle_mismatches": req_mismatch,
    }


def fuzz_general_factor(n_trials=2000, seed=20261222):
    """Apply factorCore to arbitrary valid groups (single-tail edges allowed)."""
    rng = random.Random(seed)
    tested = 0
    ok = 0
    failures = []
    for trial in range(n_trials):
        sources, targets, edges, V = random_tiny_instance(rng)
        by_head = defaultdict(list)
        for i, (_t, h, _w) in enumerate(edges):
            by_head[h].append(i)
        groups = [g for g in by_head.values() if len(g) >= 2]
        if not groups:
            continue
        group = rng.choice(groups)
        if len(group) > 2 and rng.random() < 0.5:
            group = rng.sample(group, rng.randint(2, len(group)))
        inter = edges[group[0]][0]
        for i in group[1:]:
            inter &= edges[i][0]
        verts = bit_list(inter)
        k = rng.randint(0, len(verts))
        core = 0
        for v in rng.sample(verts, k):
            core |= v
        head = edges[group[0]][1]
        new_edges, _V2 = apply_factor_groups(
            edges, V, [(0, 0, 0, head, core, tuple(group))])
        before = brute_opt(sources, targets, edges)
        after = brute_opt(sources, targets, new_edges)
        tested += 1
        if before == after:
            ok += 1
        elif len(failures) < 5:
            failures.append({"trial": trial, "before": before, "after": after})
    return {"trials": n_trials, "factor_tests": tested,
            "opt_preserved": ok, "failures": failures}


# ---------------------------------------------------------------------------
# Solving a (compressed) Task


def solve_task(task, *, pool_seeds=12, pool_orders=8):
    idx = _Index(task)
    res = evaluate(task, _index=idx)
    if res is None or res["witness"] is None:
        return {"opt": None, "status": "no_witness", "method": "none"}
    lb = res["lower"]
    ub = int(res["upper"])
    if lb == ub:
        return {"opt": ub, "status": "certified", "method": f"base_{res['rule']}"}
    info = pool_lp_resolve(task, idx, ub, seeds=range(pool_seeds),
                           n_orders=pool_orders, sep_rounds=10, sep_tries=4)
    if info["exact_closed"]:
        return {"opt": int(info["dual_value"]), "status": "certified",
                "method": "pool_lp"}
    if info["dual_exact"] and info["primal_feasible"] and \
            info["dual_value"] == info["primal_cost"]:
        return {"opt": int(info["dual_value"]), "status": "certified",
                "method": "pool_lp"}
    exact = exact_cut_lp_opt(task, idx)
    if exact.get("checked_equal"):
        return {"opt": int(exact["exact_opt"]), "status": "certified",
                "method": "exact_lp_ilp"}
    return {"opt": None, "status": "unresolved", "method": "unresolved"}


# ---------------------------------------------------------------------------
# Real-network audit workers


def _real_one(args):
    name, target, archive_opt, tag, chain_failing, data_dir = args
    ds = _get_ds(name, data_dir)
    t0 = time.perf_counter()
    task, _verts, _edges = extract_task(ds, target)
    V = max([task.sources.bit_length(), task.targets.bit_length()]
            + [max(a.bit_length(), b.bit_length()) for a, b, _ in task.edges])
    before = graph_stats(list(task.edges), V)
    sm, tm, edges, V2, info = compress_iteratively(
        task.sources, task.targets, list(task.edges), V)
    after = graph_stats(edges, V2)
    ctask = Task(sm, tm, tuple(edges))
    solved = solve_task(ctask)
    orig_opt = archive_opt
    orig_source = "archive" if archive_opt is not None else None
    if orig_opt is None:
        osolve = solve_task(task)
        orig_opt = osolve["opt"]
        orig_source = osolve["method"]
    match = (solved["opt"] is not None and orig_opt is not None
             and solved["opt"] == orig_opt)
    return {
        "dataset": name,
        "target": target,
        "mandatory_suffices": bool(tag),
        "chain_failing": bool(chain_failing),
        "before": before,
        "after": after,
        "factor_groups": info["factor_groups"],
        "factor_edges": info["factor_edges"],
        "factor_exact_delta_tau": info["factor_exact_delta_tau"],
        "factor_bound_delta_tau": info["factor_bound_delta_tau"],
        "dominance_deleted": info["dominance_deleted"],
        "dominance_tail_inclusion": info["dominance_tail_inclusion"],
        "dominance_prerequisite": info["dominance_prerequisite"],
        "rounds": info["rounds"],
        "opt_archived": orig_opt,
        "opt_compressed": solved["opt"],
        "opt_source": orig_source,
        "method": solved["method"],
        "match": bool(match),
        "seconds": round(time.perf_counter() - t0, 3),
    }


def _real_one_wrapper(args):
    return _real_one(args)


LOW_THRESHOLDS = (
    ("M_le_5", "M", 5),
    ("M_le_8", "M", 8),
    ("M_le_10", "M", 10),
    ("M_le_20", "M", 20),
    ("tau_le_15", "tau", 15),
    ("tau_le_16", "tau", 16),
    ("tau_le_30", "tau", 30),
)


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


def _low_buckets(rows, phase):
    out = {}
    n = len(rows)
    for label, key, th in LOW_THRESHOLDS:
        count = sum(1 for r in rows if r[phase][key] <= th)
        out[label] = {
            "threshold": th,
            "count": count,
            "fraction": round(count / n, 4) if n else None,
        }
    return out


def summarize_real(rows):
    n = len(rows)
    out = {"n": n}
    for phase in ("before", "after"):
        for key in ("V", "E", "M", "tau"):
            vals = [r[phase][key] for r in rows]
            out[f"{phase}_{key}"] = {
                "sum": int(sum(vals)),
                "median": _quantiles(vals)["median"] if vals else None,
                "mean": round(sum(vals) / n, 1) if n else None,
                "max": max(vals) if vals else None,
            }
    for key in ("E", "M", "tau", "V"):
        bsum = out[f"before_{key}"]["sum"]
        asum = out[f"after_{key}"]["sum"]
        out[f"delta_{key}"] = {
            "sum": asum - bsum,
            "relative": round((asum - bsum) / bsum, 4) if bsum else None,
        }
    out["factor_groups"] = int(sum(r["factor_groups"] for r in rows))
    out["factor_edges"] = int(sum(r["factor_edges"] for r in rows))
    out["factor_exact_delta_tau"] = int(
        sum(r["factor_exact_delta_tau"] for r in rows))
    out["factor_bound_delta_tau"] = int(
        sum(r["factor_bound_delta_tau"] for r in rows))
    out["dominance_deleted"] = int(sum(r["dominance_deleted"] for r in rows))
    out["dominance_tail_inclusion"] = int(
        sum(r["dominance_tail_inclusion"] for r in rows))
    out["dominance_prerequisite"] = int(
        sum(r["dominance_prerequisite"] for r in rows))
    out["opt_checked"] = sum(1 for r in rows if r["opt_archived"] is not None)
    out["opt_matched"] = sum(1 for r in rows if r["match"])
    out["opt_mismatches"] = [
        {"dataset": r["dataset"], "target": r["target"],
         "archived": r["opt_archived"], "compressed": r["opt_compressed"],
         "method": r["method"]}
        for r in rows
        if r["opt_archived"] is not None and not r["match"]
    ][:20]
    out["unresolved"] = sum(1 for r in rows if r["opt_compressed"] is None)
    out["methods"] = dict(Counter(r["method"] for r in rows))
    out["low_tentacle_after"] = _low_buckets(rows, "after")
    out["low_tentacle_before"] = _low_buckets(rows, "before")
    out["avg_seconds"] = round(sum(r["seconds"] for r in rows) / n, 3) if n else None
    return out


# ---------------------------------------------------------------------------
# TentacleFPT schedule-decomposition prototype


INF = 10 ** 15


def _build_single_tail_graph(edges, V):
    """Hub-reduced ordinary digraph for single-tail edges (tail size <= 1)."""
    arcs = []
    rootless = []
    n = V
    for tail, head, w in edges:
        if tail.bit_count() > 1:
            continue
        heads = [b.bit_length() - 1 for b in bit_list(head)]
        if not heads:
            continue
        if len(heads) == 1:
            hh = heads[0]
            if tail == 0:
                rootless.append((hh, w))
            else:
                arcs.append((tail.bit_length() - 1, hh, w))
        else:
            hub = n
            n += 1
            if tail == 0:
                rootless.append((hub, w))
            else:
                arcs.append((tail.bit_length() - 1, hub, w))
            for hh in heads:
                arcs.append((hub, hh, 0))
    return arcs, rootless, n


def steiner_table(arcs, rootless, n, source_vertices, terminals):
    """Directed Steiner DP: cost[mask] from a super-root over sources to mask."""
    k = len(terminals)
    if k == 0:
        return [0]
    root = n
    total = n + 1
    rev = [[] for _ in range(total)]
    for u, v, w in arcs:
        rev[v].append((u, w))
    for v in source_vertices:
        rev[v].append((root, 0))
    for v, w in rootless:
        rev[v].append((root, w))
    size = 1 << k
    dp = [[INF] * total for _ in range(size)]
    dp[0] = [0] * total
    for i, t in enumerate(terminals):
        dp[1 << i][t] = 0
    for mask in range(1, size):
        dist = dp[mask]
        if mask & (mask - 1):
            sub = (mask - 1) & mask
            while sub:
                other = mask ^ sub
                if sub < other:
                    dsub = dp[sub]
                    dother = dp[other]
                    for v in range(total):
                        cand = dsub[v] + dother[v]
                        if cand < dist[v]:
                            dist[v] = cand
                sub = (sub - 1) & mask
        # reverse Dijkstra with initial distances dist
        heap = [(dist[v], v) for v in range(total) if dist[v] < INF]
        import heapq
        heapq.heapify(heap)
        while heap:
            d, u = heapq.heappop(heap)
            if d != dist[u]:
                continue
            for p, w in rev[u]:
                nd = d + w
                if nd < dist[p]:
                    dist[p] = nd
                    heapq.heappush(heap, (nd, p))
    return [dp[mask][root] for mask in range(size)]


def _schedule_cost(seq, sources, targets, D_all, D_index, tables):
    r = len(seq)
    sum_w = sum(e[2] for e in seq)
    n_d = len(D_all)
    active = [False] * n_d
    amax = [r] * n_d
    for tb in bit_list(targets):
        v = tb.bit_length() - 1
        k = D_index.get(v)
        if k is not None:
            active[k] = True
            if r < amax[k]:
                amax[k] = r
    for i, (tail, _head, _w) in enumerate(seq):
        for tb in bit_list(tail):
            v = tb.bit_length() - 1
            k = D_index.get(v)
            if k is not None:
                active[k] = True
                if i < amax[k]:
                    amax[k] = i
    active_bits = 0
    for k in range(n_d):
        if active[k]:
            active_bits |= 1 << k
    dp = {0: 0}
    for j in range(r + 1):
        Rj = sources if j == 0 else seq[j - 1][1]
        table = tables[Rj]
        must = 0
        for k in range(n_d):
            if active[k] and amax[k] < j:
                must |= 1 << k
        ndp = {}
        for mask, cost in dp.items():
            if (mask & must) != must:
                continue
            remaining = active_bits & ~mask
            allowed = 0
            rem = remaining
            while rem:
                b = rem & -rem
                k = b.bit_length() - 1
                if amax[k] >= j:
                    allowed |= b
                rem ^= b
            sub = allowed
            while True:
                stc = table[sub]
                if stc < INF:
                    nm = mask | sub
                    val = cost + stc
                    if val < ndp.get(nm, INF):
                        ndp[nm] = val
                if sub == 0:
                    break
                sub = (sub - 1) & allowed
        dp = ndp
        if not dp:
            return INF
    return sum_w + dp.get(active_bits, INF)


def tentacle_schedule_opt(sources, targets, edges, V, *, max_m=6,
                          max_demands=8, time_cap=5.0):
    """Exact schedule-decomposition prototype for small |M|, tau instances."""
    t0 = time.perf_counter()
    multi = [(t, h, w) for t, h, w in edges if t.bit_count() >= 2]
    if len(multi) > max_m:
        return {"status": "skipped_multi", "multi": len(multi),
                "seconds": round(time.perf_counter() - t0, 3)}
    demands = set()
    for tb in bit_list(targets):
        v = tb.bit_length() - 1
        if not (sources >> v) & 1:
            demands.add(v)
    for tail, _head, _w in multi:
        for tb in bit_list(tail):
            v = tb.bit_length() - 1
            if not (sources >> v) & 1:
                demands.add(v)
    D_all = sorted(demands)
    if len(D_all) > max_demands:
        return {"status": "skipped_demands", "multi": len(multi),
                "demands": len(D_all),
                "seconds": round(time.perf_counter() - t0, 3)}
    D_index = {v: i for i, v in enumerate(D_all)}
    arcs, rootless, n = _build_single_tail_graph(edges, V)
    R_masks = {sources} | {h for _t, h, _w in multi}
    tables = {}
    for R in R_masks:
        rv = [b.bit_length() - 1 for b in bit_list(R)]
        tables[R] = steiner_table(arcs, rootless, n, rv, D_all)

    best = INF
    best_seq = None
    used = [False] * len(multi)
    seq = []
    state = {"timeout": False}

    def rec(sum_w):
        nonlocal best, best_seq
        if time.perf_counter() - t0 > time_cap:
            state["timeout"] = True
            return
        cost = _schedule_cost(seq, sources, targets, D_all, D_index, tables)
        if cost < best:
            best = cost
            best_seq = list(seq)
        for i, e in enumerate(multi):
            if used[i]:
                continue
            if sum_w + e[2] >= best:
                continue
            used[i] = True
            seq.append(e)
            rec(sum_w + e[2])
            seq.pop()
            used[i] = False
            if state["timeout"]:
                return

    rec(0)
    return {
        "status": "timeout" if state["timeout"] else "solved",
        "opt": None if best >= INF else int(best),
        "multi": len(multi),
        "demands": len(D_all),
        "best_seq_len": len(best_seq) if best_seq is not None else 0,
        "seconds": round(time.perf_counter() - t0, 3),
    }


# ---------------------------------------------------------------------------
# Low-tentacle prototype runner


def _fpt_one(args):
    name, target, archive_opt, data_dir, max_m, max_demands, time_cap = args
    ds = _get_ds(name, data_dir)
    task, _verts, _edges = extract_task(ds, target)
    V = max([task.sources.bit_length(), task.targets.bit_length()]
            + [max(a.bit_length(), b.bit_length()) for a, b, _ in task.edges])
    sm, tm, edges, V2, _info = compress_iteratively(
        task.sources, task.targets, list(task.edges), V)
    out = tentacle_schedule_opt(
        sm, tm, edges, V2, max_m=max_m, max_demands=max_demands,
        time_cap=time_cap)
    match = (out.get("opt") is not None and archive_opt is not None
             and out["opt"] == archive_opt)
    return {
        "dataset": name,
        "target": target,
        "opt_archived": archive_opt,
        "opt_prototype": out.get("opt"),
        "status": out["status"],
        "multi": out.get("multi"),
        "demands": out.get("demands"),
        "best_seq_len": out.get("best_seq_len"),
        "match": bool(match),
        "seconds": out.get("seconds"),
    }


def run_fpt_prototype(targets, archive, data_dir, workers=16, max_m=8,
                      max_demands=10, time_cap=3.0):
    work = [(name, target, archive.get((name, target)), data_dir,
             max_m, max_demands, time_cap)
            for name, target in targets]
    t0 = time.perf_counter()
    if workers > 1 and len(work) > 1:
        import multiprocessing as mp
        ctx = mp.get_context("fork")
        with ctx.Pool(processes=workers) as pool:
            rows = list(pool.imap_unordered(_fpt_one, work, chunksize=8))
    else:
        rows = [_fpt_one(item) for item in work]
    rows.sort(key=lambda r: (r["dataset"], r["target"]))
    counts = Counter(r["status"] for r in rows)
    matched = sum(1 for r in rows if r["match"])
    solved = sum(1 for r in rows if r["status"] == "solved")
    times = [r["seconds"] for r in rows if r["seconds"] is not None]
    mismatches = [
        {"dataset": r["dataset"], "target": r["target"],
         "archived": r["opt_archived"], "prototype": r["opt_prototype"],
         "status": r["status"]}
        for r in rows if r["status"] == "solved" and not r["match"]
    ]
    return {
        "scope": f"compressed instances with |M| <= {max_m}",
        "max_demands": max_demands,
        "time_cap_seconds": time_cap,
        "targets": len(rows),
        "status_counts": dict(counts),
        "solved": solved,
        "matched_archived_opt": matched,
        "mismatches": mismatches[:20],
        "total_seconds": round(sum(times), 2),
        "median_seconds": _quantiles(times)["median"] if times else None,
        "max_seconds": max(times) if times else None,
        "wall_seconds": round(time.perf_counter() - t0, 2),
        "by_multi": {
            str(m): {
                "targets": sum(1 for r in rows if r["multi"] == m),
                "solved": sum(1 for r in rows
                              if r["multi"] == m and r["status"] == "solved"),
                "matched": sum(1 for r in rows
                               if r["multi"] == m and r["match"]),
                "timeout": sum(1 for r in rows
                               if r["multi"] == m and r["status"] == "timeout"),
            }
            for m in sorted({r["multi"] for r in rows if r["multi"] is not None})
        },
        "rows": rows,
    }


# ---------------------------------------------------------------------------
# Main


def load_archive(path):
    path = Path(path)
    if not path.exists():
        return {}
    rows = json.loads(path.read_text())["rows"]
    out = {}
    for r in rows:
        if not r.get("reachable", True):
            continue
        if r["certified"]:
            opt = r["ub"]
        else:
            opt = r.get("final_opt", r.get("enhanced_ub"))
        if opt is not None:
            out[(r["dataset"], r["target"])] = int(opt)
    return out


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-dir", default=str(default_data_dir()))
    parser.add_argument(
        "--archive",
        default=".lake/real_network_benchmark_full.json")
    parser.add_argument("--selection",
                        default="scripts/experiments/random_weight_selection.json")
    parser.add_argument("--workers", type=int, default=16)
    parser.add_argument("--fuzz-trials", type=int, default=2000)
    parser.add_argument("--general-fuzz-trials", type=int, default=2000)
    parser.add_argument("--limit", type=int, default=None)
    parser.add_argument("--skip-fuzz", action="store_true")
    parser.add_argument("--skip-real", action="store_true")
    parser.add_argument("--skip-fpt", action="store_true")
    parser.add_argument("--fpt-max-m", type=int, default=8)
    parser.add_argument("--fpt-max-demands", type=int, default=10)
    parser.add_argument("--fpt-time-cap", type=float, default=3.0)
    parser.add_argument("--out",
                        default="scripts/experiments/safe_compression_results.json")
    parser.add_argument("--full-out",
                        default=".lake/safe_compression_full.json")
    args = parser.parse_args(argv)

    fuzz = {}
    counterexamples = {}
    if not args.skip_fuzz:
        t0 = time.perf_counter()
        fuzz["safe_compression"] = fuzz_regression(args.fuzz_trials)
        fuzz["general_factor_core"] = fuzz_general_factor(args.general_fuzz_trials)
        counterexamples["dot_petal_deletion"] = dot_counterexample()
        counterexamples["core_only_replacement"] = core_only_counterexamples()
        print("fuzz:", json.dumps(fuzz, ensure_ascii=False))
        print("counterexamples:", json.dumps(counterexamples, ensure_ascii=False))
        print("fuzz seconds:", round(time.perf_counter() - t0, 1))

    if args.skip_real:
        return

    archive = load_archive(args.archive)
    print(f"archive OPT entries: {len(archive)}")
    with open(args.selection) as fh:
        selection = json.load(fh)["instances"]
    chain_failing = {(r["dataset"], r["target"]) for r in selection}

    tags = {}
    all_instances = []
    for name in ("nci_pid", "reactome"):
        ds = _get_ds(name, args.data_dir)
        ds_tags = mandatory_tags(ds)
        for target in ds.targets_list():
            tags[(name, target)] = ds_tags[target]
            all_instances.append((name, target))

    work = [(name, target, archive.get((name, target)), tags[(name, target)],
             (name, target) in chain_failing, args.data_dir)
            for name, target in all_instances]
    if args.limit is not None:
        work = work[:args.limit]
    print(f"real targets: {len(work)}; workers={args.workers}")

    t0 = time.perf_counter()
    results = []
    if args.workers > 1 and len(work) > 1:
        import multiprocessing as mp
        ctx = mp.get_context("fork")
        with ctx.Pool(processes=args.workers) as pool:
            for i, row in enumerate(
                    pool.imap_unordered(_real_one_wrapper, work, chunksize=2), 1):
                results.append(row)
                if i % 250 == 0 or i == len(work):
                    print(f"  {i}/{len(work)} in {time.perf_counter() - t0:.1f}s",
                          flush=True)
    else:
        for i, item in enumerate(work, 1):
            results.append(_real_one_wrapper(item))
            if i % 250 == 0 or i == len(work):
                print(f"  {i}/{len(work)} in {time.perf_counter() - t0:.1f}s",
                      flush=True)
    results.sort(key=lambda r: (r["dataset"], r["target"]))
    print(f"real compression done in {time.perf_counter() - t0:.1f}s")

    hard = [r for r in results if r["chain_failing"] and not r["mandatory_suffices"]]
    soft = [r for r in results if r["chain_failing"] and r["mandatory_suffices"]]
    other = [r for r in results if not r["chain_failing"]]

    def by_dataset(rows):
        return {name: summarize_real([r for r in rows if r["dataset"] == name])
                for name in sorted({r["dataset"] for r in rows})}

    summary = {
        "generated_by": "scripts/experiments/safe_compression_benchmark.py",
        "protocol": {
            "factorCore": "LeanLab.Lemmas.SunflowerCompression.factorCore: "
                          "group B of multi-tail arcs (|tail|>=2) with common "
                          "head H and core C=intersection(tails), C nonempty, "
                          "(|B|-1)*|C|>=2; petals (tail e \\ C)->{z} keep w(e), "
                          "one zero-cost join C u {z}->H; guaranteed net "
                          "tentacle drop (|B|-1)*|C|-1.",
            "groups": "greedy disjoint by exact delta_tau, fresh z per group, "
                      "iterated with Dominates to a fixpoint (max 20 outer "
                      "rounds, 12 factor subrounds, 8 dominance passes).",
            "Dominates": "LeanLab.Lemmas.SunflowerCompression.Dominates: "
                         "e2 != e1, head e1 subset head e2, w(e2)<=w(e1), and "
                         "every input of e2 is Required by some input of e1; "
                         "Requires u v via v in sources or u not in "
                         "closure(edges avoiding v).",
            "forbidden": "no same-core/different-head merge; no same-head "
                         "cheaper-edge deletion without Dominates; no naive "
                         "Requires tail deletion.",
            "opt_check": "compressed Task solved by evaluate (nested-cut dual "
                         "ascent) + cut-pool LP fallback + exact LP/ILP "
                         "checked_equal fallback; compared with archived "
                         "Stage 4B unit OPT (or recomputed if archive missing).",
            "subsets": "all 4,834 reachable targets; 650 chain-failing = "
                       "118 mandatory-edge-sufficient + 532 hard core "
                       "(astra audit split).",
            "archive": args.archive,
        },
        "fuzz": fuzz,
        "counterexamples": counterexamples,
        "real": {
            "all_4834": summarize_real(results),
            "hard_core_532": summarize_real(hard),
            "mandatory_suffices_118": summarize_real(soft),
            "other_4184": summarize_real(other),
            "by_dataset_all_4834": by_dataset(results),
            "by_dataset_hard_core": by_dataset(hard),
        },
        "hard_core_rows": [
            {k: r[k] for k in (
                "dataset", "target", "before", "after", "factor_groups",
                "dominance_deleted", "dominance_tail_inclusion",
                "dominance_prerequisite", "opt_archived", "opt_compressed",
                "method", "match")}
            for r in hard
        ],
    }

    Path(args.out).write_text(json.dumps(summary, indent=2) + "\n")
    Path(args.full_out).parent.mkdir(parents=True, exist_ok=True)
    Path(args.full_out).write_text(json.dumps(
        {"protocol": summary["protocol"], "rows": results}, indent=1) + "\n")

    for label, rows in (("all_4834", results), ("hard_core_532", hard),
                        ("mandatory_suffices_118", soft), ("other_4184", other)):
        s = summary["real"][label]
        print(f"{label}: n={s['n']} E {s['before_E']['sum']}->{s['after_E']['sum']} "
              f"M {s['before_M']['sum']}->{s['after_M']['sum']} "
              f"tau {s['before_tau']['sum']}->{s['after_tau']['sum']} "
              f"({s['delta_tau']['relative']}) "
              f"opt {s['opt_matched']}/{s['opt_checked']} "
              f"unresolved={s['unresolved']} "
              f"fc={s['factor_groups']} dom={s['dominance_deleted']}")
        for key in ("M_le_5", "M_le_10", "M_le_20", "tau_le_15", "tau_le_30",
                    "M_le_8", "tau_le_16"):
            b = s["low_tentacle_after"][key]
            print(f"    after {key}: {b['count']} ({b['fraction']})")
    if not args.skip_fpt:
        fpt_targets = [(r["dataset"], r["target"]) for r in results
                       if r["after"]["M"] <= args.fpt_max_m]
        print(f"running TentacleFPT prototype on {len(fpt_targets)} targets "
              f"with |M| <= {args.fpt_max_m} ...")
        fpt = run_fpt_prototype(
            fpt_targets, archive, args.data_dir, workers=args.workers,
            max_m=args.fpt_max_m, max_demands=args.fpt_max_demands,
            time_cap=args.fpt_time_cap)
        hard_keys = {(r["dataset"], r["target"]) for r in hard}
        fpt_rows = fpt.pop("rows")
        fpt_hard = [r for r in fpt_rows
                    if (r["dataset"], r["target"]) in hard_keys]
        fpt["hard_core_subset"] = {
            "targets": len(fpt_hard),
            "solved": sum(1 for r in fpt_hard if r["status"] == "solved"),
            "matched": sum(1 for r in fpt_hard if r["match"]),
            "timeout": sum(1 for r in fpt_hard if r["status"] == "timeout"),
            "mismatches": [
                {"dataset": r["dataset"], "target": r["target"],
                 "archived": r["opt_archived"],
                 "prototype": r["opt_prototype"], "status": r["status"]}
                for r in fpt_hard
                if r["status"] == "solved" and not r["match"]
            ][:20],
        }
        fpt["hard_core_rows"] = fpt_hard
        fpt["sample_rows"] = fpt_rows[:10]
        Path(".lake/safe_compression_fpt_full.json").write_text(
            json.dumps({"fpt": fpt, "rows": fpt_rows}, indent=1) + "\n")
        summary["fpt_prototype"] = fpt
        Path(args.out).write_text(json.dumps(summary, indent=2) + "\n")
        print("fpt status:", fpt["status_counts"],
              "matched:", fpt["matched_archived_opt"], "/", fpt["solved"],
              "by_multi:", fpt["by_multi"])
        print("fpt hard-core subset:", fpt["hard_core_subset"])
    print(f"wrote {args.out} and {args.full_out}")


if __name__ == "__main__":
    main()
