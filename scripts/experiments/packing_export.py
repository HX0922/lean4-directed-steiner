"""Emit Lean proofs for the fractional cover cases or any certified Task.

Run from the repository root after building LeanLab.Verified.CutPacking:
    python3 -m scripts.experiments.packing_export > .lake/packing_examples.lean
    lake env lean .lake/packing_examples.lean
"""

from math import ceil, lcm

from scripts.experiments.cut_packing import certificate, check
from scripts.steiner_sharing import Task, bits


def finset(indices):
    items = list(map(str, indices))
    return "{" + ", ".join(items) + "}" if items else "∅"


def vertices(mask):
    return finset(v.bit_length() - 1 for v in bits(mask))


def cases(values, default):
    return "fun\n" + "".join(f"    | {i} => {x}\n" for i, x in enumerate(values)
                              if x != default) + f"    | _ => {default}"


def proof(task: Task, packing, paid):
    """Emit one namespace body. The Lean kernel checks both sides of the gap."""
    lower, _ = check(task, packing)
    scale = lcm(*(v.denominator for v in packing.values()))
    edges = sorted(set(paid) | {i for i, (_, _, w) in enumerate(task.edges) if not w})
    return f"""def graph : DirectedSteiner ℕ ℕ where
  edges := Finset.range {len(task.edges)}
  tail := {cases([vertices(t) for t, _, _ in task.edges], "∅")}
  head := {cases([vertices(h) for _, h, _ in task.edges], "∅")}
  weight := {cases([str(w) for _, _, w in task.edges], "0")}
  sources := {vertices(task.sources)}
  targets := {vertices(task.targets)}

def selected : Finset ℕ := {finset(edges)}
def side : ℕ → Finset ℕ := {cases([vertices(x) for x in packing], "∅")}
def price : ℕ → ℕ := {cases([str(int(scale * v)) for v in packing.values()], "0")}

theorem certified : graph.Optimal selected ∧ graph.cost selected = {ceil(lower)} := by
  have hc : graph.checkPacking (Finset.range {len(packing)}) side price {scale} =
      some {ceil(lower)} := by decide
  have hf : graph.Feasible selected := by
    rw [Feasible, connects_iff_subset_closure]
    decide
  have hv : graph.cost selected = {ceil(lower)} := by decide
  exact ⟨⟨hf, fun _ hg => hv.le.trans (graph.checkPacking_sound hc hg)⟩, hv⟩

#print axioms certified"""


if __name__ == "__main__":
    from scripts.experiments.packing_benchmark import cohorts
    print("import LeanLab.Verified.CutPacking\nopen LeanLab LeanLab.DirectedSteiner\n")
    covers = next(tasks for name, tasks in cohorts() if name == "cover")
    for index in (60, 86, 111):
        task = covers[index]
        cuts, witness = certificate(task)
        assert witness is not None
        print(f"namespace Cover{index}\n")
        print(proof(task, cuts, witness))
        print(f"\nend Cover{index}\n")
