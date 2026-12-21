module

public import LeanLab.Verified.CutPacking
public import LeanLab.Verified.MandatoryPoset

/-!
# Removing redundant tail vertices

All tests refer to the original instance. We preserve the enabling condition
on every reachable state, even for cyclic graphs. This allows simultaneous
replacement on all edges and gives a local minimum-cardinality criterion.
-/

@[expose] public section

namespace LeanLab.DirectedSteiner

open Finset

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (I : DirectedSteiner V E)

/-- Whenever all of A have been reached, u has already been reached. -/
def Forces (A : Finset V) (u : V) : Prop :=
  ∀ F ⊆ I.edges, A ⊆ I.closure F → u ∈ I.closure F

/-- The largest closure avoiding a non-source u simultaneously witnesses
the failure of every implication to u. -/
theorem forces_iff (A : Finset V) (u : V) :
    I.Forces A u ↔ u ∈ I.sources ∨ ¬ A ⊆ I.closure (I.avoiding u) := by
  constructor
  · intro h
    by_cases hs : u ∈ I.sources
    · exact .inl hs
    exact .inr fun ha => ((I.requires_iff u u).mp (I.requires_refl u)).resolve_left hs
      (h _ (filter_subset _ _) ha)
  · rintro (hs | ha) F hF ht
    · exact (I.mem_closure _).mpr (.source hs)
    obtain ⟨v, hv, hn⟩ := Finset.not_subset.mp ha
    exact I.closure_downward hF ((I.requires_iff v u).mpr (.inr hn)) (ht hv)

instance (A : Finset V) (u : V) : Decidable (I.Forces A u) :=
  decidable_of_iff _ (I.forces_iff A u).symm

/-- There are no additional joint implications from a conjunction of
inputs to one vertex. A single retained witness always suffices. -/
theorem forces_iff_requires (A : Finset V) (u : V) :
    I.Forces A u ↔ u ∈ I.sources ∨ ∃ v ∈ A, I.Requires v u := by
  constructor
  · intro h
    rcases (I.forces_iff A u).mp h with hs | hn
    · exact .inl hs
    obtain ⟨v, hv, hmiss⟩ := Finset.not_subset.mp hn
    exact .inr ⟨v, hv, (I.requires_iff v u).mpr (.inr hmiss)⟩
  · rintro (hs | ⟨v, hv, h⟩) F hF ht
    · exact (I.mem_closure _).mpr (.source hs)
    exact I.closure_downward hF h (ht hv)

/-- Test each candidate against what remains. This retains a representative
when two vertices require one another. The order can be supplied externally. -/
def pruneTail : List V → Finset V → Finset V
  | [], A => A
  | u :: us, A =>
      pruneTail us (if I.Forces (A.erase u) u then A.erase u else A)

theorem pruneTail_spec (order : List V) (A : Finset V) :
    let B := I.pruneTail order A
    B ⊆ A ∧ (∀ u ∈ A, I.Forces B u) ∧
      ∀ u ∈ B, u ∈ order → ¬ I.Forces (B.erase u) u := by
  induction order generalizing A with
  | nil => exact ⟨Subset.rfl, fun _ hu _ _ h => h hu, by simp⟩
  | cons u us ih =>
    simp only [pruneTail]
    split
    · rename_i h
      obtain ⟨hs, hc, hi⟩ := ih (A.erase u)
      refine ⟨hs.trans (erase_subset _ _), ?_, ?_⟩
      · intro v hv F hF ht
        have ha : A.erase u ⊆ I.closure F := fun w hw => hc w hw F hF ht
        by_cases hEq : v = u
        · exact hEq.symm ▸ h F hF ha
        exact ha (mem_erase.mpr ⟨hEq, hv⟩)
      · intro v hv hm
        exact hi v hv ((List.mem_cons.mp hm).resolve_left (mem_erase.mp (hs hv)).1)
    · rename_i h
      obtain ⟨hs, hc, hi⟩ := ih A
      refine ⟨hs, hc, ?_⟩
      intro v hv hm
      rcases List.mem_cons.mp hm with rfl | ht
      · exact fun h' => h fun F hF ha => h' F hF ((erase_subset_erase _ hs).trans ha)
      exact hi v hv ht

private theorem irredundant_card_le {B C : Finset V}
    (hir : ∀ u ∈ B, ¬ I.Forces (B.erase u) u)
    (hBC : ∀ v ∈ C, I.Forces B v) (hCB : ∀ u ∈ B, I.Forces C u) :
    B.card ≤ C.card := by
  have hns (u : B) : u.val ∉ I.sources :=
    fun hs => hir u u.property ((I.forces_iff _ _).mpr (.inl hs))
  have onlySelf (u : B) (v : V) (hv : v ∈ B) (h : I.Requires v u) : v = u.val := by
    by_contra hn
    exact hir u u.property ((I.forces_iff_requires _ _).mpr
      (.inr ⟨v, mem_erase.mpr ⟨hn, hv⟩, h⟩))
  have hw (u : B) : ∃ v : C, I.Requires v u := by
    obtain ⟨v, hv, h⟩ := ((I.forces_iff_requires _ _).mp (hCB u u.property)).resolve_left (hns u)
    exact ⟨⟨v, hv⟩, h⟩
  let f (u : B) : C := (hw u).choose
  have hf (u : B) : I.Requires (f u) u := (hw u).choose_spec
  apply card_le_card_of_injective (f := f)
  intro u w heq
  have hw' : I.Requires (f u) w := heq.symm ▸ hf w
  rcases (I.forces_iff_requires _ _).mp (hBC (f u) (f u).property) with hs | ⟨t, ht, h⟩
  · exact (hir u u.property fun F hF _ =>
      (I.mem_closure _).mpr (hf u F hF (.source hs))).elim
  · exact Subtype.ext ((onlySelf u t ht (I.requires_trans h (hf u))).symm.trans
      (onlySelf w t ht (I.requires_trans h hw')))

/-- Among all sets with the same readiness on all original closure states,
a full pass leaves the fewest possible inputs. Different passes can keep
different representatives. -/
theorem pruneTail_minimal {order : List V} {A C : Finset V}
    (hall : ∀ u ∈ A, u ∈ order)
    (heq : ∀ F ⊆ I.edges, A ⊆ I.closure F ↔ C ⊆ I.closure F) :
    (I.pruneTail order A).card ≤ C.card := by
  obtain ⟨hs, hc, hi⟩ := I.pruneTail_spec order A
  apply I.irredundant_card_le (fun u hu => hi u hu (hall u (hs hu)))
  · exact fun _ hv F hF hb => (heq F hF).mp (fun u hu => hc u hu F hF hb) hv
  · exact fun _ hu F hF h => (heq F hF).mpr h (hs hu)

/-- A certificate for simultaneous replacement of the original tails.
Omitted inputs must be sources or forced by retained inputs. -/
def ValidTails (B : E → Finset V) : Prop :=
  ∀ e ∈ I.edges, B e ⊆ I.tail e ∧ ∀ u ∈ I.tail e, I.Forces (B e) u

instance (B : E → Finset V) : Decidable (I.ValidTails B) := by
  unfold ValidTails
  infer_instance

theorem pruneTail_valid (order : E → List V) :
    I.ValidTails (fun e => I.pruneTail (order e) (I.tail e)) := by
  intro e _
  obtain ⟨hs, hc, _⟩ := I.pruneTail_spec (order e) (I.tail e)
  exact ⟨hs, hc⟩

def withTails (B : E → Finset V) : DirectedSteiner V E := { I with tail := B }

variable {I} {B : E → Finset V}

theorem ValidTails.reach_iff (h : I.ValidTails B) {F : Finset E} (hF : F ⊆ I.edges)
    {v : V} : (I.withTails B).Reach F v ↔ I.Reach F v := by
  constructor
  · intro hr
    induction hr with
    | source hs => exact .source hs
    | @fire e v he _ hv ih =>
      have hb : B e ⊆ I.closure F := fun u hu => (I.mem_closure _).mpr (ih u hu)
      exact .fire he (fun u hu => (I.mem_closure _).mp
        ((h e (hF he)).2 u hu F hF hb)) hv
  · intro hr
    induction hr with
    | source hs => exact .source hs
    | @fire e v he _ hv ih => exact .fire he (fun u hu => ih u ((h e (hF he)).1 hu)) hv

theorem ValidTails.feasible_iff (h : I.ValidTails B) (F : Finset E) :
    (I.withTails B).Feasible F ↔ I.Feasible F := by
  constructor
  · exact fun hf => ⟨hf.1, fun t ht => (h.reach_iff hf.1).mp (hf.2 t ht)⟩
  · exact fun hf => ⟨hf.1, fun t ht => (h.reach_iff hf.1).mpr (hf.2 t ht)⟩

theorem ValidTails.optimum_eq (h : I.ValidTails B) :
    (I.withTails B).optimum = I.optimum := by
  have eq : (I.withTails B).solutions = I.solutions := by
    ext F
    rw [mem_solutions, mem_solutions, h.feasible_iff]
  unfold optimum
  rw [eq]
  rfl

theorem ValidTails.closure_eq (h : I.ValidTails B) {F : Finset E} (hF : F ⊆ I.edges) :
    (I.withTails B).closure F = I.closure F := by
  ext v
  rw [mem_closure, mem_closure, h.reach_iff hF]

section Cuts

variable (I)

/-- Keep the vertices reachable using only edges whose entire head is in X. -/
def reachableSide (X : Finset V) : Finset V :=
  I.closure (I.edges.filter fun e => I.head e ⊆ X)

theorem reachableSide_mono : Monotone I.reachableSide := by
  intro X Y h v hv
  apply (I.mem_closure _).mpr
  apply ((I.mem_closure _).mp hv).mono
  exact fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.trans h⟩

theorem reachableSide_mem (X : Finset V) : I.reachableSide X ∈ I.reachableClosures :=
  mem_image_of_mem _ (mem_powerset.mpr (filter_subset _ _))

theorem reachableSide_subset {X : Finset V} (hs : I.sources ⊆ X) :
    I.reachableSide X ⊆ X := by
  intro v hv
  cases (I.mem_closure _).mp hv with
  | source hm => exact hs hm
  | fire he _ hm => exact (mem_filter.mp he).2 hm

/-- The smaller side can only lose crossing edges. -/
theorem reachableSide_crossing {X : Finset V} (hs : I.sources ⊆ X)
    {e : E} (he : e ∈ I.edges)
    (hc : I.tail e ⊆ I.reachableSide X ∧ ¬ I.head e ⊆ I.reachableSide X) :
    I.tail e ⊆ X ∧ ¬ I.head e ⊆ X := by
  refine ⟨hc.1.trans (I.reachableSide_subset hs), fun hh => hc.2 ?_⟩
  exact fun _ hv => (I.mem_closure _).mpr (.fire (mem_filter.mpr ⟨he, hh⟩)
    (fun _ hu => (I.mem_closure _).mp (hc.1 hu)) hv)

/-- One inequality for each reachable closure missing some target suffices.
The state-count bound in MandatoryPoset applies to these distinct sides. -/
theorem cutFeasible_iff_reachable {x : E → ℕ} {q : ℕ} :
    CutFeasible I x q ↔ ∀ X ∈ I.reachableClosures, ¬ I.targets ⊆ X →
      q ≤ ∑ e ∈ I.edges, if I.tail e ⊆ X ∧ ¬ I.head e ⊆ X then x e else 0 := by
  constructor
  · intro hx X hX ht
    obtain ⟨F, _, rfl⟩ := mem_image.mp hX
    exact hx _ (fun _ hs => (I.mem_closure _).mpr (.source hs)) ht
  · intro hx X hs ht
    apply (hx _ (I.reachableSide_mem X) (fun ha => ht (ha.trans (I.reachableSide_subset hs)))).trans
    apply sum_le_sum
    intro e he
    split
    · rename_i hc
      exact (ite_eq_left (I.reachableSide_crossing hs he hc)).symm.le
    · exact Nat.zero_le _

variable {I}

private theorem ValidTails.ready (h : I.ValidTails B) {X : Finset V}
    (hX : X ∈ I.reachableClosures) {e : E} (he : e ∈ I.edges) :
    B e ⊆ X ↔ I.tail e ⊆ X := by
  obtain ⟨F, hF, rfl⟩ := mem_image.mp hX
  exact ⟨fun hb _ hu => (h e he).2 _ hu F (mem_powerset.mp hF) hb,
    fun ht => (h e he).1.trans ht⟩

/-- All scaled primal points agree, with the original edge variables and costs. -/
theorem ValidTails.cutFeasible_iff (h : I.ValidTails B) {x : E → ℕ} {q : ℕ} :
    CutFeasible (I.withTails B) x q ↔ CutFeasible I x q := by
  have eq : (I.withTails B).reachableClosures = I.reachableClosures := by
    apply image_congr
    exact fun F hF => h.closure_eq (mem_powerset.mp hF)
  rw [cutFeasible_iff_reachable, cutFeasible_iff_reachable, eq]
  apply forall_congr'
  intro X
  apply forall_congr'
  intro hX
  have hsum : (∑ e ∈ I.edges, if B e ⊆ X ∧ ¬ I.head e ⊆ X then x e else 0) =
      ∑ e ∈ I.edges, if I.tail e ⊆ X ∧ ¬ I.head e ⊆ X then x e else 0 := by
    apply sum_congr rfl
    intro e he
    simp only [h.ready hX he]
  exact imp_congr_right fun _ => iff_of_eq (congrArg (q ≤ ·) hsum)

variable {J : Type*} {js : Finset J} {X : J → Finset V} {y : J → ℕ} {scale : ℕ}

/-- Replacing each original cut by its reachable side preserves its price
and is safe even after all certified tail deletions. -/
theorem ValidTails.project_packing (h : I.ValidTails B) (hp : I.IsCutPacking js X y scale) :
    (I.withTails B).IsCutPacking js (I.reachableSide ∘ X) y scale := by
  constructor
  · intro j hj
    obtain ⟨hs, ht⟩ := hp.1 j hj
    exact ⟨fun _ hv => (I.mem_closure _).mpr (.source hv),
      fun ha => ht (ha.trans (I.reachableSide_subset hs))⟩
  · intro e he
    apply le_trans _ (hp.2 e he)
    apply sum_le_sum
    intro j hj
    unfold cutDebit
    split
    · rename_i hc
      have ht := (h.ready (I.reachableSide_mem (X j)) he).mp hc.1
      exact (ite_eq_left (I.reachableSide_crossing (hp.1 j hj).1 he ⟨ht, hc.2⟩)).symm.le
    · exact Nat.zero_le _

/-- A certificate found on the reduced instance can be used verbatim. -/
theorem ValidTails.lift_packing (h : I.ValidTails B)
    (hp : (I.withTails B).IsCutPacking js X y scale) :
    I.IsCutPacking js X y scale := by
  refine ⟨hp.1, fun e he => le_trans ?_ (hp.2 e he)⟩
  apply sum_le_sum
  intro j _
  unfold cutDebit
  split
  · rename_i hc
    exact (ite_eq_left (And.intro ((h e he).1.trans hc.1) hc.2)).symm.le
  · exact Nat.zero_le _

/-- Normalization is monotone, hence preserves nested supports as well. -/
theorem ValidTails.chainLowerBound_eq (h : I.ValidTails B) {F : Finset E} (hf : I.Feasible F) :
    (I.withTails B).chainLowerBound = I.chainLowerBound := by
  let D := I.withTails B
  apply le_antisymm
  · have hp := h.lift_packing D.chainSide_isCutPacking
    simpa using I.nested_cutPacking_le_chainLowerBound hp (fun i _ j _ =>
      (le_total i j).imp (fun hij => D.chainSide_mono hij) (fun hji => D.chainSide_mono hji)) hf
  · have hp := h.project_packing I.chainSide_isCutPacking
    have hm : Monotone (I.reachableSide ∘ I.chainSide) := I.reachableSide_mono.comp I.chainSide_mono
    simpa using D.nested_cutPacking_le_chainLowerBound hp (fun i _ j _ =>
      (le_total i j).imp (fun hij => hm hij) (fun hji => hm hji)) ((h.feasible_iff F).mpr hf)

end Cuts

section Example

-- A single producer yields both inputs. Either one can be removed, but
-- dropping both in parallel would let the second edge fire immediately.
private def pairProducer : DirectedSteiner ℕ ℕ where
  sources := {0}
  targets := {3}
  edges := {0, 1}
  tail e := if e = 0 then {0} else {1, 2}
  head e := if e = 0 then {1, 2} else {3}
  weight _ := 1

example : pairProducer.pruneTail [1, 2] {1, 2} = {2} ∧
    pairProducer.pruneTail [2, 1] {1, 2} = {1} ∧
    ¬ pairProducer.ValidTails (fun _ => ∅) := by decide

end Example

end LeanLab.DirectedSteiner
