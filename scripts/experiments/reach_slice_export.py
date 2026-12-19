"""Generate local Lean checks on the full numeric graph behind a reduced task.

From the repository root after building LeanLab.Verified.ReachSlice:
    python3 -m scripts.experiments.reach_slice_export data/hypergraphs/dsh/nci_pid.json 4368
    lake env lean .lake/reach-slice.lean

The generated file contains the network. Keep it under .lake/ and out of Git.
"""

import argparse
from collections import defaultdict, deque
import json
from pathlib import Path

from scripts.experiments.automatic_rank import distances
from scripts.experiments.cut_packing import certificate, check
from scripts.steiner_sharing import Task, bits


def reduce_graph(graph, target, *, all_producers=False):
    """Intersect forward-enabled edges with producers in the backward cone."""
    sources = set(graph["sources"])
    edges = graph["edges"]
    waiting, producing = defaultdict(list), defaultdict(list)
    pending = []
    for i, edge in enumerate(edges):
        if edge["w"] != 1 or not edge["tail"] or not edge["head"]:
            raise ValueError("Expected unit prices and nonempty inputs and outputs")
        pending.append(len(set(edge["tail"])))
        for v in set(edge["tail"]):
            waiting[v].append(i)
        for v in edge["head"]:
            producing[v].append(i)

    reached = set(sources)
    queue = deque(reached)
    while queue:
        for i in waiting[queue.popleft()]:
            pending[i] -= 1
            if not pending[i]:
                for v in edges[i]["head"]:
                    if v not in reached:
                        reached.add(v)
                        queue.append(v)
    if target not in reached or target in sources:
        raise ValueError("Expected a reachable non-source target")

    backward = {target}
    queue.append(target)
    while queue:
        for i in producing[queue.popleft()]:
            if pending[i] and not all_producers:
                continue
            for v in edges[i]["tail"]:
                if v not in backward:
                    backward.add(v)
                    queue.append(v)
    kept = [i for i, e in enumerate(edges) if not pending[i]
            and not backward.isdisjoint(e["head"])]

    # Only the solver uses local numbering. The proof refers to the original
    # vertex and edge indices, including any parallel edges.
    inputs = {target}
    outputs = set()
    for i in kept:
        inputs.update(edges[i]["tail"])
        outputs.update(edges[i]["head"])
    names = sorted(inputs | outputs)
    ids = {v: 1 << i for i, v in enumerate(names)}

    def mask(vs):
        return sum(ids[v] for v in set(vs))

    task = Task(mask(sources & inputs), ids[target],
                tuple((mask(edges[i]["tail"]), mask(edges[i]["head"]), 1) for i in kept))
    return task, reached, kept, names


def witness(graph, target, *, all_producers=False):
    task, reached, kept, names = reduce_graph(graph, target, all_producers=all_producers)
    chain = distances(task, [1] * len(kept))[task.targets]
    packing, paid = certificate(task)
    lower, _ = check(task, packing)
    if paid is None or lower != len(paid) or lower <= chain:
        raise ValueError(f"Target {target} does not give a strict matched example "
                         f"(chain={chain}, packing={lower}, selected={paid is not None})")
    if any(price != 1 for price in packing.values()):
        raise ValueError("Expected a unit packing")
    selected = [kept[i] for i in paid]
    cuts = [[names[v.bit_length() - 1] for v in bits(side)] for side in packing]
    print(f"target={target} retained={len(kept)} vertices={len(names)} "
          f"chain={chain} packing={len(cuts)} selected={len(selected)}", flush=True)
    return reached, kept, selected, cuts, chain


def row(xs):
    return " ".join(str(int(x)) for x in xs)


def table(rows):
    return ",".join(row(r) for r in rows)


def emit(graph, target, reached, kept, selected, cuts, chain):
    """Write a proof about the full graph. No Python assertion is a Lean hypothesis."""
    edges = graph["edges"]
    return f'''import LeanLab.Verified.ReachSlice
open LeanLab LeanLab.DirectedSteiner

def row (s : String) : Finset ℕ := ((s.splitOn " ").map String.toNat!).toFinset
def rows (s : String) : Array (Finset ℕ) := ((s.splitOn ",").map row).toArray

def tails := rows "{table(e["tail"] for e in edges)}"
def heads := rows "{table(e["head"] for e in edges)}"
def graph : DirectedSteiner ℕ ℕ where
  edges := Finset.range {len(edges)}
  tail e := tails[e]!
  head e := heads[e]!
  weight _ := 1
  sources := row "{row(graph["sources"])}"
  targets := {{{target}}}

def envelope := row "{row(sorted(reached))}"
def kept := row "{row(kept)}"
def selected := row "{row(selected)}"
def sides := rows "{table(cuts)}"
def reduced := graph.reachSlice kept

theorem certified : graph.Optimal selected ∧ graph.optimum = ↑({len(cuts)} : ℕ) ∧
    graph.chainLowerBound = {chain} := by
  have hs : graph.ValidSlice envelope kept := by native_decide
  have hc : reduced.checkPacking (Finset.range {len(cuts)}) (fun j => sides[j]!)
      (fun _ => 1) 1 = some {len(cuts)} := by native_decide
  have hf : reduced.Feasible selected := by
    rw [Feasible, connects_iff_subset_closure]
    native_decide
  have hw : graph.cost selected = {len(cuts)} := by native_decide
  obtain ⟨ho, hv⟩ := hs.certify hc hf hw
  refine ⟨ho, hv, hs.chain_eq_of_first_layer (k := {chain - 1}) hf (fun _ _ => rfl) ?_ ?_ ?_⟩
  all_goals native_decide

#print axioms certified
'''


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graph", type=Path)
    parser.add_argument("target", type=int)
    parser.add_argument("--all-producers", action="store_true",
                        help="traverse backward before filtering forward-disabled producers")
    args = parser.parse_args()
    data = json.loads(args.graph.read_text())
    cert = witness(data, args.target, all_producers=args.all_producers)
    out = Path(".lake/reach-slice.lean")
    out.parent.mkdir(exist_ok=True)
    out.write_text(emit(data, args.target, *cert))
    print(out)
