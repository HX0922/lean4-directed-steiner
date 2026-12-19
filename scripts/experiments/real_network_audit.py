"""Audit unit-cost targets without using cut packing to select essential edges.

Run python3 -m scripts.experiments.real_network_audit --data-dir data/hypergraphs/dsh
from the repository root. Only aggregate counts and the five previously published
residuals are printed. The stored benchmark supplies the chain-tight counts.
"""

import argparse
import json
from pathlib import Path

from scripts.experiments.real_network_benchmark import Dataset, default_data_dir, extract_task
from scripts.experiments.cut_packing import check, multi_cut_packing
from scripts.steiner_sharing import bits


def deletion_masks(ds):
    """Bit i at v says v remains reachable if edge i alone is deleted.

    One extra bit represents the original graph. Intersect availability across
    each input set, clear the edge's own bit, and union into each output.
    Start from sources and iterate to the least fixed point, including cycles.
    In parallel compute unit chain distances from the same sources.
    """
    m = len(ds.costs)
    if any(w != 1 for w in ds.costs):
        raise ValueError("Unit costs required")
    every = (1 << (m + 1)) - 1
    mask = [0] * ds.n
    depth = [m + 1] * ds.n
    for s in ds.sources:
        mask[s], depth[s] = every, 0
    changed = True
    while changed:
        changed = False
        for i, (tail, head) in enumerate(zip(ds.tail_sets, ds.head_sets)):
            live, d = every, 0
            for v in tail:
                live &= mask[v]
                d = max(d, depth[v])
            live &= ~(1 << i)
            if live:
                for v in head:
                    if live & ~mask[v] or d + 1 < depth[v]:
                        mask[v] |= live
                        depth[v] = min(depth[v], d + 1)
                        changed = True
    return mask, depth


def suffices(ds, forced, target):
    reached = set(ds.sources)
    edges = [b.bit_length() - 1 for b in bits(forced)]
    before = -1
    while before != len(reached):
        before = len(reached)
        for i in edges:
            if ds.tail_sets[i] <= reached:
                reached.update(ds.head_sets[i])
    return target in reached


def audit(ds, archive):
    mask, depth = deletion_masks(ds)
    m = len(ds.costs)
    totals = archive["totals"]
    targets = [v for v in ds.targets if mask[v] & (1 << m)]
    assert targets == ds.targets_list()
    assert len(targets) == totals["targets"]
    assert sum(depth[v] for v in targets) == totals["sum_lb_chain"]
    forced_solves = forced_improves = 0
    for v in targets:
        forced = ((1 << m) - 1) & ~mask[v]
        if suffices(ds, forced, v):
            assert depth[v] <= forced.bit_count()
            forced_solves += 1
            forced_improves += depth[v] < forced.bit_count()

    # Check the raw rational total before any rounding. A ceiling alone
    # cannot establish equality of the fractional and integer optima.
    residual = {}
    for record in archive["residual_instances"]:
        t = record["target"]
        task, _, _ = extract_task(ds, t)
        candidate = multi_cut_packing(task)
        price, _ = check(task, candidate["packing"])
        witness = set(candidate["witness"])
        assert not task.targets & ~task.closure(paid=witness)
        assert len(witness) == record["final_opt"]
        residual[t] = {"packed": str(price), "feasible_cost": len(witness)}

    chain_gap = len(targets) - totals["chain_equals_opt"]
    return {
        "targets": len(targets),
        "mandatory_edges_suffice": forced_solves,
        "chain_below_opt": chain_gap,
        "chain_below_opt_and_mandatory_edges_suffice": forced_improves,
        "chain_below_opt_and_mandatory_edges_insufficient": chain_gap - forced_improves,
        "unrounded_residuals": residual,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-dir", type=Path, default=default_data_dir())
    args = parser.parse_args()
    report = Path(__file__).with_name("real_network_benchmark_results.json")
    baseline = json.loads(report.read_text())["datasets"]
    print(json.dumps({name: audit(Dataset(name, args.data_dir), archive)
                      for name, archive in baseline.items()}, indent=2))
