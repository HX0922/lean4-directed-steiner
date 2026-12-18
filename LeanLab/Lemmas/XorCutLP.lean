import LeanLab.Verified.DirectedSteiner
import LeanLab.Lemmas.XorFamily
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Unbounded separation between linear rank lower bound and full fractional Cut-LP

For every `d ≥ 1`, on `xorInstance d`:
1. Any cut avoiding all free XOR edges has an `𝔽₂`-subspace on its source side, hence
   misses at least `2^(d-1)` nonzero vectors.
2. Assigning `x = 1 / 2^(d-1)` to each of the `2^d - 1` paid edges and `x = 1` to free
   edges satisfies EVERY directed B-cut at fractional cost `(2^d - 1) / 2^(d-1) = 2 - 2^(1-d) < 2`.
3. Summing over all `2^d - 1` kernel-hyperplane cuts proves the matching LP lower bound
   `LP_cut = 2 - 2^(1-d)`.
4. Combined with `xor_rank_lower` (`LB_rank = OPT = d`), the ratio `LB_rank / LP_cut`
   exceeds `d / 2` and grows unboundedly with `d`.
-/

namespace LeanLab.DirectedSteiner

open Finset Module

/-- Fractional selection `x e / q` (in exact integer arithmetic with denominator `q`)
satisfies every directed B-cut of `I`. -/
def CutFeasible {V E : Type*} [DecidableEq V] [DecidableEq E]
    (I : DirectedSteiner V E) (x : E → ℕ) (q : ℕ) : Prop :=
  ∀ X : Finset V, I.sources ⊆ X → ¬ I.targets ⊆ X →
    q ≤ ∑ e ∈ I.edges, if I.tail e ⊆ X ∧ ¬ I.head e ⊆ X then x e else 0

/-- Scaled fractional cost `q * LP_cost(x/q) = ∑ e ∈ I.edges, I.weight e * x e`. -/
def fracCost {V E : Type*} (I : DirectedSteiner V E) (x : E → ℕ) : ℕ :=
  ∑ e ∈ I.edges, I.weight e * x e

/-- Fractional solution `x(paid) = 1 / 2^(d-1)`, `x(free) = 1` (scaled by `q = 2^(d-1)`). -/
def xorFracSol (d : ℕ) : XorEdge d → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => 2 ^ (d - 1)

/-- If `0 ∈ X ⊆ 𝔽₂^d` has no free XOR edge crossing out of `X`, then `X` is an `𝔽₂`-subspace. -/
theorem subspace_of_no_free_xor_cut {d : ℕ} {X : Finset (XorVert d)}
    (h0 : (0 : XorVert d) ∈ X)
    (hclosed : ∀ u ∈ X, ∀ v ∈ X, u + v ∈ X) :
    ∃ M : Submodule (ZMod 2) (XorVert d), (M : Set (XorVert d)) = (X : Set (XorVert d)) := by
  sorry

/-- Every proper `𝔽₂`-subspace of `𝔽₂^d` has cardinality at most `2^(d-1)`. -/
theorem card_le_half_of_proper_subspace {d : ℕ} (hd : 1 ≤ d)
    (M : Submodule (ZMod 2) (XorVert d)) (hproper : M ≠ ⊤) :
    Nat.card M ≤ 2 ^ (d - 1) := by
  sorry

/-- `xorFracSol d / 2^(d-1)` satisfies every directed B-cut of `xorInstance d`. -/
theorem xor_cutLP_feasible {d : ℕ} (hd : 1 ≤ d) :
    CutFeasible (xorInstance d) (xorFracSol d) (2 ^ (d - 1)) := by
  sorry

/-- Its scaled fractional cost is `2^d - 1`, so `LP_cost = (2^d - 1) / 2^(d-1) < 2`. -/
theorem xor_cutLP_cost (d : ℕ) :
    fracCost (xorInstance d) (xorFracSol d) = 2 ^ d - 1 := by
  sorry

/-- Matching kernel-hyperplane dual lower bound: every Cut-LP feasible solution costs
at least `(2^d - 1) / 2^(d-1) = 2 - 2^(1-d)`. -/
theorem xor_cutLP_lower {d : ℕ} (hd : 1 ≤ d) {x : XorEdge d → ℕ} {q : ℕ}
    (hcut : CutFeasible (xorInstance d) x q) :
    (2 ^ d - 1) * q ≤ 2 ^ (d - 1) * fracCost (xorInstance d) x := by
  sorry

/-- Crown-jewel separation theorem: for every `d ≥ 1`, `LB_rank = OPT = d` while there is
a Cut-LP feasible solution of cost `< 2`, giving `OPT / LP_cut > d / 2 → ∞`. -/
theorem xor_unbounded_gap {d : ℕ} (hd : 1 ≤ d) :
    ∃ (x : XorEdge d → ℕ) (q : ℕ), 0 < q ∧
      CutFeasible (xorInstance d) x q ∧
      fracCost (xorInstance d) x < 2 * q ∧
      ∀ F, (xorInstance d).Feasible F →
        d * fracCost (xorInstance d) x < 2 * q * (xorInstance d).cost F := by
  sorry

end LeanLab.DirectedSteiner
