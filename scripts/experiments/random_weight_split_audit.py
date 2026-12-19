"""Cross-tabulate the random-weight perturbation with the mandatory-edge audit.

`docs/experiments/2026-12-19-real-networks.md` (astra's review) splits the 650
chain-failing instances into

  * mandatory edges suffice: deleting any single edge of the forced set makes
    the target unreachable, and the forced set alone reaches the target;
  * mandatory edges insufficient: chain < OPT and the forced set alone does not
    reach the target (the 532-instance "hard" core of the 650).

The deletion-mask recurrence is the same one used by
`scripts/experiments/real_network_audit.py` (astra); it is repeated here so
this experiment is self-contained.  It computes, for every vertex, the bitset
of single-edge deletions under which it remains reachable.  Bit m (the extra
bit) is the original graph.

Run from the repository root:

    python3 -m scripts.experiments.random_weight_split_audit
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

from scripts.experiments.real_network_benchmark import Dataset, default_data_dir
from scripts.steiner_sharing import bits


def deletion_masks(ds):
    """Bit i at v says v stays reachable after deleting edge i alone.

    Bit m is the original-graph reachability bit.  Sources start with all bits
    set; an edge clears its own deletion bit and intersects the masks of its
    tail.  The least fixed point is computed by relaxation.
    """
    m = len(ds.costs)
    every = (1 << (m + 1)) - 1
    mask = [0] * ds.n
    for s in ds.sources:
        mask[s] = every
    changed = True
    while changed:
        changed = False
        for i, (tail, head) in enumerate(zip(ds.tail_sets, ds.head_sets)):
            live = every
            for v in tail:
                live &= mask[v]
            live &= ~(1 << i)
            if live:
                for v in head:
                    new = live & ~mask[v]
                    if new:
                        mask[v] |= new
                        changed = True
    return mask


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


def mandatory_tags(ds):
    """dict target -> bool: do all forced edges alone reach the target?"""
    mask = deletion_masks(ds)
    m = len(ds.costs)
    tags = {}
    for v in ds.targets_list():
        forced = ((1 << m) - 1) & ~mask[v]
        tags[v] = suffices(ds, forced, v)
    return tags


def cross_tab(instances, tags, summary):
    """Split residual/base-gap rows of one summary by mandatory-edge tag."""
    by_scenario = {}
    out = {}
    for subset_value in (True, False):
        name = "mandatory_suffices" if subset_value else "mandatory_insufficient"
        instances_sub = [r for r in instances if tags[(r["dataset"], r["target"])] == subset_value]
        keys = {(r["dataset"], r["target"]) for r in instances_sub}
        rows = summary["scenarios"]
        n_scenarios = len(rows)
        total_rows = len(instances_sub) * n_scenarios
        residual = [r for r in summary["residual_rows"]
                    if (r["dataset"], r["target"]) in keys]
        pool = [r for r in residual if r["method"] == "pool_lp_exact"]
        exact = [r for r in residual if r["method"] == "exact_lp_ilp"]
        entry = {
            "instances": len(instances_sub),
            "rows": total_rows,
            "base_strict_certified": total_rows - len(residual),
            "base_gap_rows": len(residual),
            "base_gap_rate": round(len(residual) / total_rows, 6) if total_rows else None,
            "pool_exact": len(pool),
            "exact_lp_ilp": len(exact),
            "certified": total_rows,
            "unresolved": 0,
            "by_scenario": {},
        }
        for key in rows:
            fam, seed = key.split(":seed")
            seed = int(seed)
            sub_res = [r for r in residual
                       if r["family"] == fam and r["seed"] == seed]
            entry["by_scenario"][key] = {
                "base_strict_certified": len(instances_sub) - len(sub_res),
                "base_gap_rows": len(sub_res),
                "pool_exact": sum(1 for r in sub_res if r["method"] == "pool_lp_exact"),
                "exact_lp_ilp": sum(1 for r in sub_res if r["method"] == "exact_lp_ilp"),
                "certified": len(instances_sub),
            }
        out[name] = entry
    return out


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-dir", default=str(default_data_dir()))
    parser.add_argument("--selection",
                        default="scripts/experiments/random_weight_selection.json")
    parser.add_argument("--results",
                        default="scripts/experiments/random_weight_perturbation_results.json")
    parser.add_argument("--all-targets-results",
                        default="scripts/experiments/random_weight_all_targets_results.json")
    parser.add_argument("--out",
                        default="scripts/experiments/random_weight_split_audit.json")
    args = parser.parse_args(argv)

    data_dir = Path(args.data_dir)
    with open(args.selection) as fh:
        selection = json.load(fh)["instances"]
    sel_keys = {(r["dataset"], r["target"]) for r in selection}

    tags = {}
    all_instances = []
    for name in ("nci_pid", "reactome"):
        ds = Dataset(name, data_dir)
        ds_tags = mandatory_tags(ds)
        for target, flag in ds_tags.items():
            tags[(name, target)] = flag
        for target in ds.targets_list():
            all_instances.append({"dataset": name, "target": target})

    selection_instances = [
        {"dataset": r["dataset"], "target": r["target"]} for r in selection]
    assert {(r["dataset"], r["target"]) for r in selection_instances} == sel_keys

    with open(args.results) as fh:
        summary = json.load(fh)

    counts = {}
    for name in ("nci_pid", "reactome", "all"):
        if name == "all":
            rows = [r for r in selection_instances]
        else:
            rows = [r for r in selection_instances if r["dataset"] == name]
        sufficient = sum(1 for r in rows if tags[(r["dataset"], r["target"])])
        counts[name] = {
            "chain_failing": len(rows),
            "mandatory_suffices": sufficient,
            "mandatory_insufficient": len(rows) - sufficient,
        }

    split = cross_tab(selection_instances, tags, summary)

    all_tags = {k: v for k, v in tags.items()}
    all_counts = {}
    for name in ("nci_pid", "reactome", "all"):
        rows = all_instances if name == "all" else [
            r for r in all_instances if r["dataset"] == name]
        sufficient = sum(1 for r in rows if all_tags[(r["dataset"], r["target"])])
        all_counts[name] = {
            "targets": len(rows),
            "mandatory_suffices": sufficient,
            "mandatory_insufficient": len(rows) - sufficient,
        }

    all_targets_split = {}
    if Path(args.all_targets_results).exists():
        with open(args.all_targets_results) as fh:
            all_summary = json.load(fh)
        # Restrict the cross-tab to the instances present in this experiment.
        all_targets_split = cross_tab(all_instances, all_tags, all_summary)

    # Which of the exact LP+ILP rows lie in the 532-instance hard core?
    exact_rows = []
    for r in summary["residual_rows"]:
        if r["method"] == "exact_lp_ilp":
            exact_rows.append({
                "family": r["family"], "seed": r["seed"],
                "dataset": r["dataset"], "target": r["target"],
                "mandatory_suffices": tags[(r["dataset"], r["target"])],
                "exact_lp_value": r["exact_lp_value"],
                "exact_opt": r["exact_opt"], "exact_gap": r["exact_gap"],
            })

    out = {
        "generated_by": "scripts/experiments/random_weight_split_audit.py",
        "method": "mandatory edges = single-edge deletions that disconnect the "
                  "target; deletion-mask recurrence identical to "
                  "real_network_audit.py (astra).  A target is "
                  "mandatory_sufficient when its forced set alone reaches it.",
        "selection_counts": counts,
        "selection_cross_tab": split,
        "all_target_counts": all_counts,
        "all_targets_cross_tab": all_targets_split,
        "exact_lp_ilp_rows": sorted(
            exact_rows, key=lambda r: (r["family"], r["seed"], r["target"])),
    }
    Path(args.out).write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps({
        "selection_counts": counts,
        "hard_core_base_gap_rows": split["mandatory_insufficient"]["base_gap_rows"],
        "hard_core_pool_exact": split["mandatory_insufficient"]["pool_exact"],
        "hard_core_exact_lp_ilp": split["mandatory_insufficient"]["exact_lp_ilp"],
        "suffices_base_gap_rows": split["mandatory_suffices"]["base_gap_rows"],
        "all_target_counts": all_counts,
    }, indent=2))
    print(f"wrote {args.out}")


if __name__ == "__main__":
    main()
