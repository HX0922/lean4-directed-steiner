module

public import LeanLab.Verified.SunflowerCompression
public import LeanLab.Verified.CutPacking
public import Mathlib.Data.Finset.Option

/-!
# Full cut relaxation under common-core factoring

For every denominator, projecting away the free join coordinate recovers
exactly the original feasible points. A canonical extension sets that
coordinate to one. In either direction all original edge prices are retained.
The cut maps also transport sparse dual certificates with unchanged prices.
-/

@[expose] public section

namespace LeanLab.DirectedSteiner

open Finset

variable {V E J : Type*} [DecidableEq V] [DecidableEq E]

namespace CoreCut

/-- Exclude the auxiliary vertex exactly when the core is present but
the common head is incomplete. This prevents the free join from crossing. -/
def lift (C H X : Finset V) : Finset (Option V) :=
  if C ⊆ X ∧ ¬ H ⊆ X then X.image some else insert none (X.image some)

/-- The auxiliary edge costs zero, so its numerator can be set to q. -/
def extend (x : E → ℕ) (q : ℕ) : Option E → ℕ
  | none => q
  | some e => x e

variable {A C H X : Finset V} {Y : Finset (Option V)}

private theorem image_subset_iff :
    A.image some ⊆ Y ↔ A ⊆ eraseNone Y := by
  constructor
  · exact fun h _ ha => mem_eraseNone.mpr (h (mem_image_of_mem _ ha))
  · intro h v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    exact mem_eraseNone.mp (h hu)

private theorem image_lift_iff :
    A.image some ⊆ lift C H X ↔ A ⊆ X := by
  rw [image_subset_iff]
  have h : eraseNone (lift C H X) = X := by
    ext v
    unfold lift
    split <;> simp
  rw [h]

private theorem none_outside : none ∉ lift C H X ↔ C ⊆ X ∧ ¬ H ⊆ X := by
  unfold lift
  split <;> simp_all

variable (I : DirectedSteiner V E) {B : Finset E}

private theorem join_not_crossing (B : Finset E) (C H X : Finset V) :
    ¬ ((I.factorCore B C H).tail none ⊆ lift C H X ∧
      ¬ (I.factorCore B C H).head none ⊆ lift C H X) := by
  change ¬ (insert none (C.image some) ⊆ lift C H X ∧ ¬ H.image some ⊆ lift C H X)
  rw [insert_subset_iff, image_lift_iff, image_lift_iff]
  exact fun h => none_outside.mpr ⟨h.1.2, h.2⟩ h.1.1

/-- Every original edge crossing the lifted side also crossed the old side. -/
private theorem lift_crossing (hH : ∀ e ∈ B, I.head e = H) (e : E) :
    (I.factorCore B C H).tail (some e) ⊆ lift C H X ∧
      ¬ (I.factorCore B C H).head (some e) ⊆ lift C H X →
    I.tail e ⊆ X ∧ ¬ I.head e ⊆ X := by
  by_cases hb : e ∈ B
  · simp only [factorCore, ite_eq_left hb, image_lift_iff, singleton_subset_iff,
      none_outside, hH e hb]
    rintro ⟨hp, hc, hh⟩
    refine ⟨fun u hu => ?_, hh⟩
    by_cases h : u ∈ C
    · exact hc h
    exact hp (mem_sdiff.mpr ⟨hu, h⟩)
  · simp only [factorCore, ite_eq_right hb, image_lift_iff, imp_self]

/-- Project an arbitrary source side. An original crossing is covered
either by the corresponding edge or by the free join itself. -/
private theorem project_crossing (hC : ∀ e ∈ B, C ⊆ I.tail e)
    (hH : ∀ e ∈ B, I.head e = H) {e : E}
    (hx : I.tail e ⊆ eraseNone Y ∧ ¬ I.head e ⊆ eraseNone Y) :
    ((I.factorCore B C H).tail none ⊆ Y ∧ ¬ (I.factorCore B C H).head none ⊆ Y) ∨
      ((I.factorCore B C H).tail (some e) ⊆ Y ∧ ¬ (I.factorCore B C H).head (some e) ⊆ Y) := by
  by_cases hb : e ∈ B
  · by_cases hz : none ∈ Y
    · left
      change insert none (C.image some) ⊆ Y ∧ ¬ H.image some ⊆ Y
      rw [insert_subset_iff, image_subset_iff, image_subset_iff, ← hH e hb]
      exact ⟨⟨hz, (hC e hb).trans hx.1⟩, hx.2⟩
    · right
      simp only [factorCore, ite_eq_left hb, image_subset_iff, singleton_subset_iff]
      exact ⟨sdiff_subset.trans hx.1, hz⟩
  · right
    simpa only [factorCore, ite_eq_right hb, image_subset_iff] using hx

private theorem sum_edges (B : Finset E) (C H : Finset V) (f : Option E → ℕ) :
    ∑ e ∈ (I.factorCore B C H).edges, f e = f none + ∑ e ∈ I.edges, f (some e) := by
  change ∑ e ∈ insert none (I.edges.image some), f e = _
  rw [sum_insert (by simp), sum_image (fun _ _ _ _ he => Option.some.inj he)]

end CoreCut

open CoreCut

variable (I : DirectedSteiner V E) {B : Finset E} {C H : Finset V}
  {x : E → ℕ} {z : Option E → ℕ} {q : ℕ}

/-- Projection drops just the free join and never changes the objective. -/
theorem factorCore_fracCost (B : Finset E) (C H : Finset V) (z : Option E → ℕ) :
    fracCost (I.factorCore B C H) z = fracCost I (z ∘ some) := by
  unfold fracCost
  rw [sum_edges]
  simp [factorCore]

/-- Every feasible fractional point projects, with no requirement on
the join coordinate other than feasibility. -/
theorem factorCore_project_fractional (hH : ∀ e ∈ B, I.head e = H)
    (hz : CutFeasible (I.factorCore B C H) z q) :
    CutFeasible I (z ∘ some) q := by
  intro X hs ht
  have hx := hz (lift C H X) (image_lift_iff.mpr hs) (fun h => ht (image_lift_iff.mp h))
  rw [sum_edges, ite_eq_right (join_not_crossing I B C H X), zero_add] at hx
  apply hx.trans
  apply sum_le_sum
  intro e _
  split
  · rename_i hc
    exact (ite_eq_left (lift_crossing I hH e hc)).symm.le
  · exact Nat.zero_le _

/-- Feasibility is equivalent to feasibility of the canonical extension.
For a common positive denominator q, the new variable represents 1. -/
theorem factorCore_cutFeasible_iff (hC : ∀ e ∈ B, C ⊆ I.tail e)
    (hH : ∀ e ∈ B, I.head e = H) :
    CutFeasible (I.factorCore B C H) (extend x q) q ↔ CutFeasible I x q := by
  refine ⟨fun hz => I.factorCore_project_fractional hH hz, ?_⟩
  intro hx Y hs ht
  rw [sum_edges]
  by_cases h : (I.factorCore B C H).tail none ⊆ Y ∧ ¬ (I.factorCore B C H).head none ⊆ Y
  · rw [ite_eq_left h]
    exact Nat.le_add_right _ _
  rw [ite_eq_right h, zero_add]
  apply (hx (eraseNone Y) (image_subset_iff.mp hs) (fun h => ht (image_subset_iff.mpr h))).trans
  apply sum_le_sum
  intro e _
  split
  · rename_i hc
    exact (ite_eq_left ((project_crossing I hC hH hc).resolve_left h)).symm.le
  · exact Nat.zero_le _

/-- Equality of attainable scaled costs, including the case of infeasibility. -/
theorem factorCore_cutCost_iff (hC : ∀ e ∈ B, C ⊆ I.tail e)
    (hH : ∀ e ∈ B, I.head e = H) (q b : ℕ) :
    (∃ z, CutFeasible (I.factorCore B C H) z q ∧ fracCost (I.factorCore B C H) z = b) ↔
      (∃ x, CutFeasible I x q ∧ fracCost I x = b) := by
  constructor
  · rintro ⟨z, hz, hw⟩
    exact ⟨z ∘ some, I.factorCore_project_fractional hH hz,
      (I.factorCore_fracCost B C H z).symm.trans hw⟩
  · rintro ⟨x, hx, hw⟩
    exact ⟨extend x q, (I.factorCore_cutFeasible_iff hC hH).mpr hx,
      (I.factorCore_fracCost B C H (extend x q)).trans hw⟩

variable {js : Finset J} {X : J → Finset V} {Y : J → Finset (Option V)}
  {y : J → ℕ} {scale : ℕ}

/-- The lifted sides keep every price and charge nothing to the free join. -/
theorem factorCore_lift_packing (hH : ∀ e ∈ B, I.head e = H)
    (hp : I.IsCutPacking js X y scale) :
    (I.factorCore B C H).IsCutPacking js (lift C H ∘ X) y scale := by
  constructor
  · intro j hj
    obtain ⟨hs, ht⟩ := hp.1 j hj
    exact ⟨image_lift_iff.mpr hs, fun h => ht (image_lift_iff.mp h)⟩
  · intro a ha
    cases a with
    | none =>
      have hz : ∑ j ∈ js, (I.factorCore B C H).cutDebit (lift C H ∘ X) y none j = 0 :=
        sum_eq_zero (fun j _ => ite_eq_right (join_not_crossing I B C H (X j)))
      rw [hz]
      exact Nat.zero_le _
    | some e =>
      have he : e ∈ I.edges := by simpa [factorCore] using ha
      apply le_trans _ (hp.2 e he)
      apply sum_le_sum
      intro j _
      unfold cutDebit
      split
      · rename_i hc
        exact (ite_eq_left (lift_crossing I hH e hc)).symm.le
      · exact Nat.zero_le _

/-- Project a sparse certificate from the factored instance. Any charge
passed through the join is covered by its zero aggregate budget. -/
theorem factorCore_project_packing (hC : ∀ e ∈ B, C ⊆ I.tail e)
    (hH : ∀ e ∈ B, I.head e = H)
    (hp : (I.factorCore B C H).IsCutPacking js Y y scale) :
    I.IsCutPacking js (eraseNone ∘ Y) y scale := by
  constructor
  · intro j hj
    obtain ⟨hs, ht⟩ := hp.1 j hj
    exact ⟨image_subset_iff.mp hs, fun h => ht (image_subset_iff.mpr h)⟩
  · intro e he
    let K := I.factorCore B C H
    have hn := hp.2 none (mem_insert_self _ _)
    have he' := hp.2 (some e) (mem_insert_of_mem (mem_image_of_mem _ he))
    calc
      _ ≤ (∑ j ∈ js, K.cutDebit Y y none j) + ∑ j ∈ js, K.cutDebit Y y (some e) j := by
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro j _
        unfold cutDebit
        split
        · rename_i hc
          rcases project_crossing I hC hH (Y := Y j) hc with hz | ha
          · exact (ite_eq_left hz).symm.le.trans (Nat.le_add_right _ _)
          · exact (ite_eq_left ha).symm.le.trans (Nat.le_add_left _ _)
        · exact Nat.zero_le _
      _ ≤ scale * K.weight none + scale * K.weight (some e) := Nat.add_le_add hn he'
      _ = scale * I.weight e := by simp [K, factorCore]

/-- Optional coordinate upper bounds are respected by the canonical extension. -/
theorem factorCore_extend_le (B : Finset E) (C H : Finset V)
    (hx : ∀ e ∈ I.edges, x e ≤ q) :
    ∀ a ∈ (I.factorCore B C H).edges, extend x q a ≤ q := by
  intro a ha
  cases a with
  | none => exact le_rfl
  | some e => exact hx e (by simpa [factorCore] using ha)

/-- Erasing the auxiliary vertex preserves nesting. Thus factoring cannot
improve the chain bound on a feasible instance. -/
theorem factorCore_chainLowerBound_le (hC : ∀ e ∈ B, C ⊆ I.tail e)
    (hH : ∀ e ∈ B, I.head e = H) {F : Finset E} (hf : I.Feasible F) :
    (I.factorCore B C H).chainLowerBound ≤ I.chainLowerBound := by
  let K := I.factorCore B C H
  have hp := I.factorCore_project_packing hC hH K.chainSide_isCutPacking
  have hm : Monotone (eraseNone ∘ K.chainSide) := eraseNone.monotone.comp K.chainSide_mono
  simpa using I.nested_cutPacking_le_chainLowerBound hp (fun i _ j _ =>
    (le_total i j).imp (fun hij => hm hij) (fun hji => hm hji)) hf

namespace CoreCut

/-- Two available petals still need a common input 3. Before factoring the
unit price of the last edge comes after producing 3. Afterwards the join is
free and the payments for the petal and the core can occur in parallel. -/
def chainExample : DirectedSteiner ℕ ℕ where
  sources := {0, 1, 2}
  targets := {4}
  edges := {0, 1, 2}
  tail e := if e = 0 then {0} else {3, e}
  head e := if e = 0 then {3} else {4}
  weight _ := 1

/-- A common-core factorization with a strict drop in the chain bound. -/
theorem chainExample_drop :
    (∀ e ∈ ({1, 2} : Finset ℕ), ({3} : Finset ℕ) ⊆ chainExample.tail e) ∧
    (∀ e ∈ ({1, 2} : Finset ℕ), chainExample.head e = {4}) ∧
    chainExample.optimum = (2 : ℕ) ∧ chainExample.chainLowerBound = 2 ∧
    (chainExample.factorCore {1, 2} {3} {4}).chainLowerBound = 1 := by decide

end CoreCut

end LeanLab.DirectedSteiner
