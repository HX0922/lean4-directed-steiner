"""A synthetic positive integer objective with a strict cut gap on a fixed graph.

The certificate records only zero-based indices into the local unit-cost JSON.
No edge is removed from the problem. H is a support for the two upper bounds.
Run python3 -m scripts.experiments.cut_triangle PATH/nci_pid.json --emit-lean
and lake env lean .lake/cut-triangle.lean after building LeanLab.Verified.CutTriangle.
"""

import argparse
import json
from itertools import combinations
from pathlib import Path

from scripts.experiments.cut_packing import check
from scripts.experiments.reach_slice_export import row, table
from scripts.steiner_sharing import Task, bits

TARGET = 4785
A, B, C = 732, 4105, 7901
H = frozenset((
    732, 977, 985, 1896, 1947, 2053, 2075, 2924, 2942, 3587, 3607, 3635,
    3676, 4105, 4159, 4164, 4192, 4459, 5361, 6019, 7582, 7892, 7901, 8267,
    8272, 8281, 8289, 8319, 8326, 8332, 8340, 8348, 8355, 8363, 8369, 8379,
    8397, 8409, 8417, 8435,
))


def mask(vertices):
    return sum(1 << v for v in set(vertices))


def certificate(graph, k):
    if k < 1:
        raise ValueError("expected k >= 1")
    sources = mask(graph["sources"])
    target = 1 << TARGET
    edges = [(mask(e["tail"]), mask(e["head"])) for e in graph["edges"]]
    support = sorted(H)

    def reach(removed):
        reached = sources
        before = None
        while before != reached:
            before = reached
            for i in support:
                tail, head = edges[i]
                if i not in removed and not tail & ~reached:
                    reached |= head
        return reached

    # Every nonmandatory edge receives x = 1/2. A cut crossed by just one
    # support edge would make that edge mandatory, so x covers every cut.
    mandatory = {i for i in H if not reach({i}) & target}
    pivots = {A, B, C}
    if not reach(set()) & target or mandatory & pivots or len(mandatory) != 8:
        raise ValueError("unexpected single-edge deletion results")
    omissions = [set(pair) for pair in combinations((A, B, C), 2)]
    omissions.extend({i} for i in sorted(mandatory))
    groups = {B: set(), A: set(), C: set()}
    for i in sorted(H - mandatory - pivots):
        for p in groups:
            if not reach({p, i}) & target:
                groups[p].add(i)
                omissions.append({p, i})
                break
        else:
            raise ValueError(f"no blocking pair for support edge {i}")

    # The support part of each cut must be exactly its designated pair or
    # singleton. The high price outside H also rules out cheaper solutions there.
    sides = []
    for omitted in omissions:
        side = reach(omitted)
        crossed = {i for i in H if not edges[i][0] & ~side and edges[i][1] & ~side}
        if side & target or crossed != omitted:
            raise ValueError(f"invalid cut for {omitted}")
        sides.append(side)
    if [len(groups[p]) for p in (A, B, C)] != [14, 10, 5]:
        raise ValueError("unexpected group partition")

    weights = [37 + 4 * k] * len(edges)
    for i in H:
        weights[i] = len(groups[i]) + 2 * k if i in pivots else 1
    task = Task(sources, target, tuple((*e, w) for e, w in zip(edges, weights)))
    packing = {s: k if j < 3 else 1 for j, s in enumerate(sides)}
    lower, _ = check(task, packing)
    numerator = sum(weights[i] * (2 if i in mandatory else 1) for i in H)
    if lower != 37 + 3 * k or 2 * lower != numerator:
        raise ValueError("fractional upper and lower bounds differ")

    chosen = mandatory | groups[B] | {A, C}
    if not task.closure(paid=chosen) & target or sum(weights[i] for i in chosen) != lower + k:
        raise ValueError("no matching integer witness")
    print(f"target={TARGET} k={k} cuts={len(sides)} LP={lower} OPT={lower + k}")
    return mandatory, groups, chosen, sides


def emit(graph, k, mandatory, groups, chosen, sides):
    """Export the whole numerical graph. Python assertions are not Lean premises."""
    edges = graph["edges"]
    used_sources = set(graph["sources"]) & {v for i in H for v in edges[i]["tail"]}
    extra = [[v.bit_length() - 1 for v in bits(side & ~mask(graph["sources"]))]
             for side in sides]
    lp, opt = 37 + 3 * k, 37 + 4 * k
    return f'''import LeanLab.Verified.CutTriangle
open LeanLab LeanLab.DirectedSteiner Finset

def row (s : String) : Finset ℕ := ((s.splitOn " ").map String.toNat!).toFinset
def rows (s : String) : Array (Finset ℕ) := ((s.splitOn ",").map row).toArray

def tails := rows "{table(e["tail"] for e in edges)}"
def heads := rows "{table(e["head"] for e in edges)}"
def support := row "{row(sorted(H))}"
def mandatory := row "{row(sorted(mandatory))}"
def selected := row "{row(sorted(chosen))}"
def extra := rows "{table(extra)}"
def graph : DirectedSteiner ℕ ℕ where
  edges := range {len(edges)}
  tail e := tails[e]!
  head e := heads[e]!
  weight e := if e = {A} then {len(groups[A]) + 2*k} else
    if e = {B} then {len(groups[B]) + 2*k} else
    if e = {C} then {len(groups[C]) + 2*k} else if e ∈ support then 1 else {opt}
  sources := row "{row(graph["sources"])}"
  targets := {{{TARGET}}}

def sides (j : ℕ) := extra[j]! ∪ graph.sources
def price (j : ℕ) := if j < 3 then {k} else 1
def js := range {len(sides)}
def x (e : ℕ) : ℕ := if e ∈ support then (if e ∈ mandatory then 2 else 1) else 0

-- For positive reachability tests it suffices to start with fewer sources.
def small : DirectedSteiner ℕ ℕ := {{ graph with sources := row "{row(sorted(used_sources))}" }}

private theorem liftReach {{F : Finset ℕ}} (h : small.targets ⊆ small.closure F) :
    graph.targets ⊆ graph.closure F := by
  have hs : small.sources ⊆ graph.sources := by native_decide
  intro v hv
  apply (graph.mem_closure F).mpr
  have hr := (small.mem_closure F).mp (h hv)
  clear hv
  induction hr with
  | source hi => exact .source (hs hi)
  | fire he _ hhead ih => exact .fire he ih hhead

theorem certified :
    (∀ e ∈ graph.edges, 0 < graph.weight e) ∧ graph.optimum = ↑({opt} : ℕ) ∧
    (∀ e, x e ≤ 2) ∧ CutFeasible graph x 2 ∧ fracCost graph x = {2*lp} ∧
    ∀ z q, CutFeasible graph z q → q * {lp} ≤ fracCost graph z := by
  have hout : ∀ e ∈ graph.edges, e ∉ support →
      (∑ j ∈ js, price j) + {k} ≤ graph.weight e := by native_decide
  have hp : graph.IsCutPacking js sides price 1 := by
    refine graph.packing_of_support ?_ ?_ hout
    · have hmiss : ∀ j ∈ js, ¬ graph.targets ⊆ sides j := by native_decide
      exact fun j hj => ⟨subset_union_right, hmiss j hj⟩
    · native_decide
  have total : ∑ j ∈ js, price j = {lp} := by native_decide
  refine ⟨by native_decide, ?_, ?_, ?_, by native_decide, ?_⟩
  · apply (graph.optimum_eq_iff _).mpr
    have hw : graph.cost selected = {opt} := by native_decide
    refine ⟨selected, ⟨?_, fun F hf => ?_⟩, hw⟩
    · rw [Feasible, connects_iff_subset_closure]
      exact ⟨by native_decide, liftReach (by native_decide)⟩
    · have h := graph.triangle_le_cost (a := {A}) (b := {B}) (c := {C}) hp
        (by decide) (by decide) (by decide) (by native_decide) (by native_decide)
        (by native_decide) hout hf
      rw [hw]
      simpa only [total] using h
  · intro e
    unfold x
    split_ifs <;> decide
  · apply graph.cutFeasible_of_deletions (H := support)
    · rw [Feasible, connects_iff_subset_closure]
      exact ⟨by native_decide, liftReach (by native_decide)⟩
    · native_decide
    · have hd : ∀ e ∈ support, x e < 2 → small.targets ⊆ small.closure (support.erase e) :=
        by native_decide
      exact fun e he hx => liftReach (hd e he hx)
  · intro z q hz
    simpa only [total, one_mul] using graph.cutPacking_le_fracCost hp hz

#print axioms certified
'''


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graph", type=Path)
    parser.add_argument("--k", type=int, default=1)
    parser.add_argument("--emit-lean", action="store_true")
    args = parser.parse_args()
    data = json.loads(args.graph.read_text())
    result = certificate(data, args.k)
    if args.emit_lean:
        out = Path(".lake/cut-triangle.lean")
        out.parent.mkdir(exist_ok=True)
        out.write_text(emit(data, args.k, *result))
        print(out)
