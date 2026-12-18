module

public import LeanLab.Verified.DirectedSteiner
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Linear rank certificates for shared Steiner costs

Each vertex carries a subspace of linear observations. Count the dimension
gained from the whole head conditional on the whole tail and the sources.
Checking one local inequality per available edge gives a global lower bound.
-/

@[expose] public section

namespace LeanLab.DirectedSteiner

open Finset Module

variable {V E K W : Type*} [DecidableEq V] [DecidableEq E]
  [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  (I : DirectedSteiner V E) (U : V → Submodule K W)

noncomputable def spaceDim (A : Submodule K W) : ℕ := finrank K A

noncomputable def obsRank (X : Finset V) : ℕ := spaceDim (X.sup U)

omit [DecidableEq V] in
theorem obsRank_mono {X Y : Finset V} (h : X ⊆ Y) : obsRank U X ≤ obsRank U Y :=
  Submodule.finrank_mono (Finset.sup_mono h)

/-- Diminishing returns, by the dimension formula for two subspaces. -/
theorem rank_gain_mono {X Y : Finset V} (h : X ⊆ Y) (H : Finset V) :
    obsRank U (Y ∪ H) - obsRank U Y ≤ obsRank U (X ∪ H) - obsRank U X := by
  have hxy : X.sup U ≤ Y.sup U := Finset.sup_mono h
  have hm : finrank K ↥(X.sup U ⊓ H.sup U) ≤ finrank K ↥(Y.sup U ⊓ H.sup U) :=
    Submodule.finrank_mono (inf_le_inf_right _ hxy)
  have hx := Submodule.finrank_sup_add_finrank_inf_eq (X.sup U) (H.sup U)
  have hy := Submodule.finrank_sup_add_finrank_inf_eq (Y.sup U) (H.sup U)
  simp only [obsRank, Finset.sup_union]
  unfold spaceDim
  omega

noncomputable def rankCharge (e : E) : ℕ :=
  obsRank U (I.sources ∪ I.tail e ∪ I.head e) - obsRank U (I.sources ∪ I.tail e)

private theorem rank_rooted {F : Finset E} (h : I.Rooted F) :
    obsRank U (I.available F) ≤ obsRank U I.sources + ∑ e ∈ F, I.rankCharge U e := by
  induction h with
  | empty => simp [available]
  | @add G e _ fresh ready ih =>
    have sub : I.sources ∪ I.tail e ⊆ I.available G :=
      union_subset subset_union_left ready
    have gain := rank_gain_mono U sub (I.head e)
    have shift : I.available (insert e G) = I.available G ∪ I.head e := by
      rw [available, available, biUnion_insert, ← union_assoc, union_right_comm]
    rw [shift, sum_insert fresh]
    unfold rankCharge at *
    omega

/-- A joint observation is counted just once, even on a selected set with cycles. -/
theorem rank_demand {F : Finset E} (hf : I.Feasible F) :
    obsRank U (I.sources ∪ I.targets) - obsRank U I.sources ≤
      ∑ e ∈ F, I.rankCharge U e := by
  obtain ⟨hsub, hr, _⟩ := I.active_spec F
  have ht : I.sources ∪ I.targets ⊆ I.available (I.active F) :=
    union_subset subset_union_left ((I.connects_iff_subset_closure F).mp hf.2)
  have total := (obsRank_mono U ht).trans (I.rank_rooted U hr)
  have lower : obsRank U (I.sources ∪ I.targets) - obsRank U I.sources ≤
      ∑ e ∈ I.active F, I.rankCharge U e := by omega
  exact lower.trans (sum_le_sum_of_subset hsub)

/-- Linear rank gives a one-shot lower bound, with rational unit price `a / d`. -/
theorem rank_bound (a d : ℕ)
    (localPrice : ∀ e ∈ I.edges, a * I.rankCharge U e ≤ d * I.weight e)
    {F : Finset E} (hf : I.Feasible F) :
    a * (obsRank U (I.sources ∪ I.targets) - obsRank U I.sources) ≤ d * I.cost F := by
  apply (Nat.mul_le_mul_left a (I.rank_demand U hf)).trans
  rw [cost, mul_sum, mul_sum]
  exact sum_le_sum fun e he => localPrice e (hf.1 he)

/-- Combine several rank labels, for example projections modulo cheaper directions,
using a common denominator and one shared budget per edge. -/
theorem rank_family_bound {J : Type*} (js : Finset J)
    (labels : J → V → Submodule K W) (a : J → ℕ) (d : ℕ)
    (prices : ∀ e ∈ I.edges, (∑ j ∈ js, a j * I.rankCharge (labels j) e) ≤ d * I.weight e)
    {F : Finset E} (hf : I.Feasible F) :
    (∑ j ∈ js, a j * (obsRank (labels j) (I.sources ∪ I.targets) -
      obsRank (labels j) I.sources)) ≤ d * I.cost F := by
  calc
    _ ≤ ∑ j ∈ js, a j * (∑ e ∈ F, I.rankCharge (labels j) e) :=
      sum_le_sum fun j _ => Nat.mul_le_mul_left _ (I.rank_demand (labels j) hf)
    _ = ∑ e ∈ F, ∑ j ∈ js, a j * I.rankCharge (labels j) e := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ e ∈ F, d * I.weight e := sum_le_sum fun e he => prices e (hf.1 he)
    _ = _ := by rw [cost, mul_sum]

end LeanLab.DirectedSteiner
