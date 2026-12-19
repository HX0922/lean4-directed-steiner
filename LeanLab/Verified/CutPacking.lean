module

public import LeanLab.Verified.ChainPotential
public import LeanLab.Verified.XorCutLP

/-!
# Sparse directed hypergraph cut packings

A certificate lists only cuts carrying a price. The checker uses source sides
and natural numerators with a common denominator. A nested support has an
intrinsic limitation: on feasible instances its total price cannot exceed
the maximum chain potential, regardless of how the cuts were selected.
-/

@[expose] public section

namespace LeanLab.DirectedSteiner

open Finset

variable {V E J : Type*} [DecidableEq V] [DecidableEq E]
  (I : DirectedSteiner V E) (js : Finset J) (X : J → Finset V) (y : J → ℕ)

/-- The price charged by a cut to a crossing edge, in numerator units. -/
def cutDebit (e : E) (j : J) : ℕ :=
  if I.tail e ⊆ X j ∧ ¬ I.head e ⊆ X j then y j else 0

/-- Check just the listed source sides and each edge's aggregate debit. -/
def IsCutPacking (scale : ℕ) : Prop :=
  (∀ j ∈ js, I.sources ⊆ X j ∧ ¬ I.targets ⊆ X j) ∧
    ∀ e ∈ I.edges, ∑ j ∈ js, I.cutDebit X y e j ≤ scale * I.weight e

instance (scale : ℕ) : Decidable (I.IsCutPacking js X y scale) := by
  unfold IsCutPacking
  infer_instance

variable {js X y} {scale : ℕ}

/-- Weak duality for rational primal and dual solutions. The two denominators
are independent. -/
theorem cutPacking_le_fracCost (hp : I.IsCutPacking js X y scale)
    {x : E → ℕ} {q : ℕ} (hx : CutFeasible I x q) :
    q * (∑ j ∈ js, y j) ≤ scale * fracCost I x := by
  rw [Finset.mul_sum, fracCost, Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ js, ∑ e ∈ I.edges, I.cutDebit X y e j * x e := by
      apply sum_le_sum
      intro j hj
      have hb := Nat.mul_le_mul_right (y j) (hx (X j) (hp.1 j hj).1 (hp.1 j hj).2)
      rw [sum_mul] at hb
      apply hb.trans
      apply sum_le_sum
      intro e _
      unfold cutDebit
      split <;> simp [Nat.mul_comm, *]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro e he
      rw [← sum_mul, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (hp.2 e he)

/-- A set of purchased edges gives an integral solution of the cut relaxation. -/
theorem cutFeasible_indicator {F : Finset E} (hf : I.Feasible F) :
    CutFeasible I (fun e => if e ∈ F then 1 else 0) 1 := by
  intro U hs ht
  obtain ⟨e, he, ht', hh⟩ := (I.connects_iff_coversCuts F).mp hf.2 (↑U)
    (coe_subset.mpr hs) (fun h => ht (coe_subset.mp h))
  have hc : I.tail e ⊆ U ∧ ¬ I.head e ⊆ U :=
    ⟨coe_subset.mp ht', fun h => hh (coe_subset.mpr h)⟩
  apply le_trans _ (single_le_sum (f := fun a =>
    if I.tail a ⊆ U ∧ ¬ I.head a ⊆ U then (if a ∈ F then 1 else 0 : ℕ) else 0)
    (fun _ _ => Nat.zero_le _) (hf.1 he))
  simp [hc, he]

/-- Every packing gives a lower bound, independently of the construction rule. -/
theorem cutPacking_le_cost (hp : I.IsCutPacking js X y scale)
    {F : Finset E} (hf : I.Feasible F) :
    ∑ j ∈ js, y j ≤ scale * I.cost F := by
  have h := I.cutPacking_le_fracCost hp (I.cutFeasible_indicator hf)
  simpa [fracCost, cost, mul_ite, ← sum_filter, inter_eq_right.mpr hf.1] using h

/-- Exploit integral prices. A gap of strictly less than one unit suffices. -/
theorem optimal_of_cutPacking (hp : I.IsCutPacking js X y scale)
    {F : Finset E} (hf : I.Feasible F)
    (hgap : scale * I.cost F < (∑ j ∈ js, y j) + scale) : I.Optimal F := by
  refine ⟨hf, fun G hg => ?_⟩
  by_contra! hlt
  have h := Nat.mul_le_mul_left scale (show I.cost G + 1 ≤ I.cost F from hlt)
  rw [Nat.mul_add, Nat.mul_one] at h
  have := I.cutPacking_le_cost hp hg
  omega

/-- A sparse certificate checker that rounds up to an integer lower bound.
An invalid certificate or zero denominator yields no value. -/
def checkPacking (js : Finset J) (X : J → Finset V) (y : J → ℕ) (scale : ℕ) : Option ℕ :=
  if 0 < scale ∧ I.IsCutPacking js X y scale then
    some (((∑ j ∈ js, y j) + scale - 1) / scale)
  else none

theorem checkPacking_sound {b : ℕ} (h : I.checkPacking js X y scale = some b)
    {F : Finset E} (hf : I.Feasible F) : b ≤ I.cost F := by
  unfold checkPacking at h
  split at h
  · rename_i hp
    cases Option.some.inj h
    apply (Nat.div_le_iff_le_mul hp.1).mpr
    rw [Nat.mul_comm (I.cost F)]
    exact Nat.sub_le_sub_right (Nat.add_le_add_right (I.cutPacking_le_cost hp.2 hf) _) _
  · contradiction

section Nested

private def missingPrice (js : Finset J) (X : J → Finset V) (y : J → ℕ) (A : Finset V) : ℕ :=
  ∑ j ∈ js, if A ⊆ X j then 0 else y j

-- In a chain the largest source side missing some member of A has a witness
-- v in A that is also missing on every smaller side.
private theorem missingPrice_le_sup
    (hchain : ∀ i ∈ js, ∀ j ∈ js, X i ⊆ X j ∨ X j ⊆ X i)
    (A : Finset V) (d : V → ℕ)
    (h : ∀ v ∈ A, missingPrice js X y {v} ≤ scale * d v) :
    missingPrice js X y A ≤ scale * A.sup d := by
  let bad := js.filter fun j => ¬ A ⊆ X j
  by_cases hn : bad.Nonempty
  · obtain ⟨i, hi, hmax⟩ := exists_max_image bad (fun j => (X j).card) hn
    obtain ⟨v, hv, hmiss⟩ := Finset.not_subset.mp (mem_filter.mp hi).2
    apply le_trans _ ((h v hv).trans (Nat.mul_le_mul_left _ (le_sup hv)))
    apply sum_le_sum
    intro j hj
    by_cases ha : A ⊆ X j
    · simp [ha]
    have hj' : j ∈ bad := mem_filter.mpr ⟨hj, ha⟩
    have hsub : X j ⊆ X i := by
      rcases hchain j hj i (mem_filter.mp hi).1 with hji | hij
      · exact hji
      · exact (eq_of_subset_of_card_le hij (hmax j hj')).symm.le
    have hno : v ∉ X j := fun hmem => hmiss (hsub hmem)
    simp [ha, hno]
  · have hz : missingPrice js X y A = 0 := by
      apply sum_eq_zero
      intro j hj
      exact ite_eq_left (by_contra fun hh => hn ⟨j, mem_filter.mpr ⟨hj, hh⟩⟩)
    simp [hz]

/-- Growing just one nested family of cuts can never improve on the chain
bound. The source sides can be arbitrary finite sets, in any order. -/
theorem nested_cutPacking_le_chainLowerBound (hp : I.IsCutPacking js X y scale)
    (hchain : ∀ i ∈ js, ∀ j ∈ js, X i ⊆ X j ∨ X j ⊆ X i)
    {F : Finset E} (hf : I.Feasible F) :
    ∑ j ∈ js, y j ≤ scale * I.chainLowerBound := by
  have hcap := (I.cutPacking_le_cost hp hf).trans
    (Nat.mul_le_mul_left scale (show I.cost F ≤ I.cost I.edges from
      sum_le_sum_of_subset hf.1))
  have hstep : ∀ e ∈ I.edges, ∀ v ∈ I.head e, missingPrice js X y {v} ≤
      scale * I.weight e + missingPrice js X y (I.tail e) := by
    intro e he v hv
    apply le_trans _ (Nat.add_le_add_right (hp.2 e he) _)
    unfold missingPrice
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases hx : v ∈ X j
    · simp [hx]
    have hhead : ¬ I.head e ⊆ X j := fun hh => hx (hh hv)
    by_cases ht : I.tail e ⊆ X j <;> simp [cutDebit, hx, hhead, ht]
  have hb : ∀ k v, missingPrice js X y {v} ≤ scale * I.chainIter k v := by
    intro k
    induction k with
    | zero =>
      intro v
      rw [chainIter, chainInit]
      split
      · rename_i hs
        have hz : missingPrice js X y {v} = 0 := by
          apply sum_eq_zero
          intro j hj
          exact ite_eq_left (singleton_subset_iff.mpr ((hp.1 j hj).1 hs))
        simp [hz]
      · apply le_trans _ hcap
        apply sum_le_sum
        intro j _
        split <;> simp
    | succ k ih =>
      intro v
      have hmin : I.chainIter (k+1) v ∈ insert (I.chainIter k v)
          ((I.edges.filter fun e => v ∈ I.head e).image fun e =>
            I.weight e + (I.tail e).sup (I.chainIter k)) := by
        rw [chainIter, chainStep]
        exact min'_mem _ _
      rcases mem_insert.mp hmin with h | h
      · rw [h]
        exact ih v
      obtain ⟨e, he, heq⟩ := mem_image.mp h
      obtain ⟨he, hv⟩ := mem_filter.mp he
      rw [← heq, Nat.mul_add]
      exact (hstep e he v hv).trans (Nat.add_le_add_left
        (missingPrice_le_sup hchain _ _ (fun u _ => ih u)) _)
  have ht : (∑ j ∈ js, y j) = missingPrice js X y I.targets :=
    sum_congr rfl fun j hj => (ite_eq_right (hp.1 j hj).2).symm
  rw [ht]
  exact missingPrice_le_sup hchain _ I.chainPotential (fun v _ => hb _ v)

/-- The converse uses threshold cuts of the chain potential. Consecutive
equal source sides can be stored as a single cut with the interval length
as price. The unit-price form below simplifies the counting argument. -/
def chainSide (k : ℕ) : Finset V :=
  I.chainSupport.filter (fun v => I.chainPotential v ≤ k)

omit [DecidableEq E] in
theorem chainSide_mono : Monotone I.chainSide := by
  intro a b hab v hv
  obtain ⟨hs, h⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hs, h.trans hab⟩

omit [DecidableEq E] in
/-- The chain bound itself packs into the full cut LP. -/
theorem chainSide_isCutPacking :
    I.IsCutPacking (range I.chainLowerBound) I.chainSide (fun _ => 1) 1 := by
  constructor
  · intro k hk
    constructor
    · intro s hs
      exact mem_filter.mpr ⟨mem_union_left _ hs, (I.chainIter_sources _ hs).trans_le
        (Nat.zero_le _)⟩
    · intro ht
      exact (Nat.not_le_of_lt (mem_range.mp hk))
        (Finset.sup_le fun v hv => (mem_filter.mp (ht hv)).2)
  · intro e he
    let a := (I.tail e).sup I.chainPotential
    let js := (range I.chainLowerBound).filter fun k =>
      I.tail e ⊆ I.chainSide k ∧ ¬ I.head e ⊆ I.chainSide k
    have hc : js ⊆ Ico a (a + I.weight e) := by
      intro k hk
      obtain ⟨ht, hh⟩ := (mem_filter.mp hk).2
      obtain ⟨v, hv, hmiss⟩ := Finset.not_subset.mp hh
      have hs : v ∈ I.chainSupport :=
        mem_union_right _ (mem_biUnion.mpr ⟨e, he, hv⟩)
      have hlt : k < I.chainPotential v :=
        lt_of_not_ge fun h => hmiss (mem_filter.mpr ⟨hs, h⟩)
      exact mem_Ico.mpr ⟨Finset.sup_le fun u hu => (mem_filter.mp (ht hu)).2,
        hlt.trans_le (by rw [Nat.add_comm]; exact I.chainPotential_edge he hv)⟩
    simp only [cutDebit, ← sum_filter, sum_const, smul_eq_mul, mul_one, one_mul]
    simpa using card_le_card hc

theorem chainLowerBound_le_fracCost {x : E → ℕ} {q : ℕ} (hx : CutFeasible I x q) :
    q * I.chainLowerBound ≤ fracCost I x := by
  simpa using I.cutPacking_le_fracCost I.chainSide_isCutPacking hx

end Nested

end LeanLab.DirectedSteiner
