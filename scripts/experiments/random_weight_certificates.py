"""Reconstruct matching rational dual and integer witnesses for the fallback rows.

Run with python3 -m scripts.experiments.random_weight_certificates --data-dir DIR
using the same two unit-cost JSON graphs as the original random-weight experiment.
The two archived samples overlap. Check each distinct fallback row exactly once.
"""

import argparse
import json
import zlib
from pathlib import Path

from scripts.experiments import random_weight_perturbation as rw


def fallback_rows():
    rows = {}
    for group in ("perturbation", "all_targets"):
        path = Path(__file__).with_name(f"random_weight_{group}_results.json")
        for row in json.loads(path.read_text())["residual_rows"]:
            if row["method"] != "exact_lp_ilp":
                continue
            key = (row["dataset"], row["family"], row["seed"], row["target"])
            if rows.setdefault(key, row["opt"]) != row["opt"]:
                raise ValueError(f"inconsistent reference costs for {key}")
    return rows


def certify(data_dir):
    datasets = {}
    for (name, family, seed, target), reference in sorted(fallback_rows().items()):
        if name not in datasets:
            datasets[name] = rw.Dataset(name, data_dir)
        ds = datasets[name]
        costs = rw.make_weights(len(ds.costs), family, name, seed)
        task, _, _ = rw.extract_task(ds, target, costs=costs)
        key = f"{name}:{family}:{seed}:{target}"
        info = rw.exact_cut_lp_opt(task, rw._Index(task), seed=zlib.crc32(key.encode()))
        if not info["checked_equal"] or info["exact_opt"] != reference:
            raise RuntimeError(f"{key}: no matching certificate for {reference}: {info}")
        yield {"dataset": name, "family": family, "seed": seed, "target": target,
               "cost": reference, "cuts": info["checked_cuts"],
               "denominator": info["checked_denominator"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-dir", type=Path, default=rw.default_data_dir())
    args = parser.parse_args()
    print(json.dumps(list(certify(args.data_dir)), indent=2))
