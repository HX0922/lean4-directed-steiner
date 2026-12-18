import LeanLab.Verified.DirectedSteiner
import LeanLab.Verified.SteinerRank
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Infinite F₂^d XOR hypergraph family: exact OPT = d via linear rank

Vertices are vectors in `XorVert d := Fin d → ZMod 2`, with source `0` and all nonzero
vectors as targets. Each nonzero vector may be bought directly from `0` at unit cost,
and any pair `(u, v)` yields `u + v` for free.

- Lower bound (`OPT ≥ d`): certified in one shot by `SteinerRank.rank_bound` with the
  canonical 1-dimensional subspace label `U v = span {v}`.
- Upper bound (`OPT ≤ d`): purchasing the `d` standard basis vectors together with free
  XOR closure reaches every vector in `Fin d → ZMod 2`.
-/

namespace LeanLab.DirectedSteiner

open Finset Module

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev XorVert (d : ℕ) := Fin d → ZMod 2

abbrev XorEdge (d : ℕ) := XorVert d ⊕ (XorVert d × XorVert d)

/-- The `d`-dimensional F₂ XOR hypergraph instance (`|T| = 2^d - 1`, `OPT = d`). -/
def xorInstance (d : ℕ) : DirectedSteiner (XorVert d) (XorEdge d) where
  edges :=
    (Finset.univ.erase (0 : XorVert d)).image Sum.inl ∪
      (Finset.univ : Finset (XorVert d × XorVert d)).image Sum.inr
  tail
    | Sum.inl _ => {0}
    | Sum.inr (u, v) => {u, v}
  head
    | Sum.inl v => {v}
    | Sum.inr (u, v) => {u + v}
  weight
    | Sum.inl _ => 1
    | Sum.inr _ => 0
  sources := {0}
  targets := Finset.univ.erase 0

/-- Canonical linear subspace label: assign each vector its 1-dimensional span. -/
noncomputable def xorLabel (d : ℕ) (v : XorVert d) : Submodule (ZMod 2) (XorVert d) :=
  Submodule.span (ZMod 2) {v}

theorem xor_rankCharge_le_weight (d : ℕ) {e : XorEdge d} (he : e ∈ (xorInstance d).edges) :
    (xorInstance d).rankCharge (xorLabel d) e ≤ (xorInstance d).weight e := by
  sorry

theorem xor_obsRank_targets (d : ℕ) :
    obsRank (xorLabel d) ((xorInstance d).sources ∪ (xorInstance d).targets) -
      obsRank (xorLabel d) (xorInstance d).sources = d := by
  sorry

/-- Linear rank lower bound: every feasible selection for `xorInstance d` costs at least `d`. -/
theorem xor_rank_lower (d : ℕ) {F : Finset (XorEdge d)} (hf : (xorInstance d).Feasible F) :
    d ≤ (xorInstance d).cost F := by
  sorry

/-- Buy the `d` standard basis vectors and take all free XOR edges. -/
def xorBasisEdges (d : ℕ) : Finset (XorEdge d) :=
  (Finset.univ : Finset (Fin d)).image (fun i => Sum.inl (Pi.single i (1 : ZMod 2))) ∪
    (Finset.univ : Finset (XorVert d × XorVert d)).image Sum.inr

theorem xor_basis_cost (d : ℕ) : (xorInstance d).cost (xorBasisEdges d) = d := by
  sorry

theorem xor_basis_feasible (d : ℕ) : (xorInstance d).Feasible (xorBasisEdges d) := by
  sorry

theorem xor_basis_optimal (d : ℕ) : (xorInstance d).Optimal (xorBasisEdges d) := by
  sorry

/-- Exact optimum of the `d`-dimensional F₂ XOR family is `d`. -/
theorem xor_optimum_eq (d : ℕ) : (xorInstance d).optimum = (d : ℕ) := by
  sorry

end LeanLab.DirectedSteiner
