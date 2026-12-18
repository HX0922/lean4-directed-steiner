module

public import LeanLab.Verified.DirectedSteiner
public import LeanLab.Verified.SteinerSharing
import Mathlib.Data.Fintype.BigOperators

/-!
# Reachable state-space upper bound via bounded mandatory-poset width

Every reachable closure `I.closure F` (`F ⊆ I.edges`) is downward-closed with respect to
the mandatory relation `I.Requires` (`SteinerSharing.closure_downward`). If the reachable
vertices can be covered by `w` chains `C : Fin w → Finset V` totally ordered by
`I.Requires`, then each downward-closed subset `Y` is uniquely determined by its prefix
lengths `i ↦ (Y ∩ C i).card`, bounding the number of distinct reachable closures by
`∏ i, ((C i).card + 1) ≤ (|I.closure I.edges| + 1) ^ w`.

Scope note: this module formalizes only the combinatorial reachable state-space upper
bound `(n + 1) ^ w` (not a dynamic programming algorithm itself).
-/

@[expose] public section

namespace LeanLab.DirectedSteiner

open Finset

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] [DecidableEq E] in
theorem requires_refl (I : DirectedSteiner V E) (v : V) : I.Requires v v :=
  fun _ _ h => h

omit [DecidableEq V] [DecidableEq E] in
theorem requires_trans (I : DirectedSteiner V E) {u v w : V}
    (huv : I.Requires u v) (hvw : I.Requires v w) : I.Requires u w :=
  fun F hF hu => hvw F hF (huv F hF hu)

/-- A vertex set `Y` is downward-closed if reaching `v ∈ Y` forces every mandatory
prerequisite `u` of `v` into `Y`. -/
def DownClosed (I : DirectedSteiner V E) (Y : Finset V) : Prop :=
  ∀ ⦃u v : V⦄, I.Requires v u → v ∈ Y → u ∈ Y

theorem closure_is_downClosed (I : DirectedSteiner V E) {F : Finset E} (hF : F ⊆ I.edges) :
    I.DownClosed (I.closure F) := by
  intro u v h hv
  exact I.closure_downward hF h hv

/-- All distinct reachable closure states attainable by sub-selections of `I.edges`. -/
def reachableClosures (I : DirectedSteiner V E) : Finset (Finset V) :=
  I.edges.powerset.image (fun F => I.closure F)

omit [DecidableEq E] in
/-- On any `Requires`-chain `C`, two downward-closed sets with equal intersection size
must have identical intersections (even when `C` contains mutually required vertices). -/
theorem inter_chain_eq_of_card_eq (I : DirectedSteiner V E) {C Y₁ Y₂ : Finset V}
    (hchain : ∀ u ∈ C, ∀ v ∈ C, I.Requires u v ∨ I.Requires v u)
    (hY₁ : I.DownClosed Y₁) (hY₂ : I.DownClosed Y₂)
    (hcard : (Y₁ ∩ C).card = (Y₂ ∩ C).card) :
    Y₁ ∩ C = Y₂ ∩ C := by
  by_cases hsub : Y₁ ∩ C ⊆ Y₂ ∩ C
  · exact eq_of_subset_of_card_le hsub hcard.ge
  · apply Eq.symm
    apply eq_of_subset_of_card_le _ hcard.le
    obtain ⟨u, hu, hnu⟩ := Finset.not_subset.mp hsub
    intro v hv
    obtain ⟨hu₁, huC⟩ := mem_inter.mp hu
    obtain ⟨hv₂, hvC⟩ := mem_inter.mp hv
    rcases hchain u huC v hvC with huv | hvu
    · exact mem_inter.mpr ⟨hY₁ huv hu₁, hvC⟩
    · exact (hnu (mem_inter.mpr ⟨hY₂ hvu hv₂, huC⟩)).elim

/-- Exact chain-cover state-space bound: `w` mandatory chains cap the number of distinct
reachable closures by `∏ i, ((C i).card + 1)`. -/
theorem card_reachableClosures_le_prod (I : DirectedSteiner V E) {w : ℕ}
    (C : Fin w → Finset V)
    (hcover : ∀ v ∈ I.closure I.edges, ∃ i, v ∈ C i)
    (hchain : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, I.Requires u v ∨ I.Requires v u) :
    I.reachableClosures.card ≤ ∏ i : Fin w, ((C i).card + 1) := by
  have properties (Y : I.reachableClosures) :
      I.DownClosed Y.val ∧ Y.val ⊆ I.closure I.edges := by
    obtain ⟨F, hF, hY⟩ := mem_image.mp Y.property
    rw [← hY]
    have hsub := mem_powerset.mp hF
    exact ⟨I.closure_is_downClosed hsub, fun _ hv =>
      (I.mem_closure _).mpr (((I.mem_closure _).mp hv).mono hsub)⟩
  let encode (Y : I.reachableClosures) (i : Fin w) : Fin ((C i).card + 1) :=
    ⟨(Y.val ∩ C i).card, Nat.lt_succ_of_le (card_le_card inter_subset_right)⟩
  have injective : Function.Injective encode := by
    intro Y Z h
    have hInter (i : Fin w) : Y.val ∩ C i = Z.val ∩ C i :=
      I.inter_chain_eq_of_card_eq (hchain i) (properties Y).1 (properties Z).1
        (congrArg Fin.val (congrFun h i))
    apply Subtype.ext
    ext v
    by_cases hv : v ∈ I.closure I.edges
    · obtain ⟨i, hi⟩ := hcover v hv
      have same : v ∈ Y.val ∩ C i ↔ v ∈ Z.val ∩ C i := by rw [hInter i]
      simpa only [mem_inter, hi, and_true] using same
    · exact iff_of_false (fun hy => hv ((properties Y).2 hy))
        (fun hz => hv ((properties Z).2 hz))
  simpa only [Fintype.card_coe, Fintype.card_pi, Fintype.card_fin] using
    Fintype.card_le_of_injective encode injective

/-- Combinatorial state-space bound: bounded mandatory-poset width `w` caps the number of
distinct reachable closures at `(n + 1)^w` (bounds the reachable state space only, without
formalizing a dynamic programming algorithm). -/
theorem card_reachableClosures_le_pow (I : DirectedSteiner V E) {w : ℕ}
    (C : Fin w → Finset V)
    (hcover : ∀ v ∈ I.closure I.edges, ∃ i, v ∈ C i)
    (hchain : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, I.Requires u v ∨ I.Requires v u)
    (hsub : ∀ i, C i ⊆ I.closure I.edges) :
    I.reachableClosures.card ≤ ((I.closure I.edges).card + 1) ^ w := by
  calc
    _ ≤ ∏ i : Fin w, ((C i).card + 1) := I.card_reachableClosures_le_prod C hcover hchain
    _ ≤ ∏ _i : Fin w, ((I.closure I.edges).card + 1) :=
      prod_le_prod fun i _ => Nat.add_le_add_right (card_le_card (hsub i)) 1
    _ = _ := by simp

end LeanLab.DirectedSteiner
