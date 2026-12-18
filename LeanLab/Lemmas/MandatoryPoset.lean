import LeanLab.Verified.DirectedSteiner
import LeanLab.Verified.SteinerSharing
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card

/-!
# Polynomial-time tractability via bounded mandatory-poset width

Every reachable closure `I.closure F` (`F ⊆ I.edges`) is downward-closed with respect to
the mandatory relation `I.Requires` (`SteinerSharing.closure_downward`). If the reachable
vertices can be covered by `w` chains `C : Fin w → Finset V` totally ordered by
`I.Requires`, then each downward-closed subset `Y` is uniquely determined by its prefix
lengths `i ↦ (Y ∩ C i).card`, bounding the entire reachable state space by
`∏ i, ((C i).card + 1) ≤ (|I.closure I.edges| + 1) ^ w`.
-/

namespace LeanLab.DirectedSteiner

open Finset

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

theorem requires_refl (I : DirectedSteiner V E) (v : V) : I.Requires v v := by
  sorry

theorem requires_trans (I : DirectedSteiner V E) {u v w : V}
    (huv : I.Requires u v) (hvw : I.Requires v w) : I.Requires u w := by
  sorry

/-- A vertex set `Y` is downward-closed if reaching `v ∈ Y` forces every mandatory
prerequisite `u` of `v` into `Y`. -/
def DownClosed (I : DirectedSteiner V E) (Y : Finset V) : Prop :=
  ∀ ⦃u v : V⦄, I.Requires v u → v ∈ Y → u ∈ Y

theorem closure_is_downClosed (I : DirectedSteiner V E) {F : Finset E} (hF : F ⊆ I.edges) :
    I.DownClosed (I.closure F) := by
  sorry

/-- All distinct reachable closure states attainable by sub-selections of `I.edges`. -/
def reachableClosures (I : DirectedSteiner V E) : Finset (Finset V) :=
  I.edges.powerset.image (fun F => I.closure F)

/-- On any `Requires`-chain `C`, two downward-closed sets with equal intersection size
must have identical intersections (even when `C` contains mutually required vertices). -/
theorem inter_chain_eq_of_card_eq (I : DirectedSteiner V E) {C Y₁ Y₂ : Finset V}
    (hchain : ∀ u ∈ C, ∀ v ∈ C, I.Requires u v ∨ I.Requires v u)
    (hY₁ : I.DownClosed Y₁) (hY₂ : I.DownClosed Y₂)
    (hcard : (Y₁ ∩ C).card = (Y₂ ∩ C).card) :
    Y₁ ∩ C = Y₂ ∩ C := by
  sorry

/-- Exact chain-cover state-space bound: `w` mandatory chains cap the number of distinct
reachable closures by `∏ i, ((C i).card + 1)`. -/
theorem card_reachableClosures_le_prod (I : DirectedSteiner V E) {w : ℕ}
    (C : Fin w → Finset V)
    (hcover : ∀ v ∈ I.closure I.edges, ∃ i, v ∈ C i)
    (hchain : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, I.Requires u v ∨ I.Requires v u) :
    I.reachableClosures.card ≤ ∏ i : Fin w, ((C i).card + 1) := by
  sorry

/-- XP state-space bound: bounded mandatory-poset width `w` gives at most `(n + 1)^w`
reachable states, yielding polynomial-time DP for every fixed `w`. -/
theorem card_reachableClosures_le_pow (I : DirectedSteiner V E) {w : ℕ}
    (C : Fin w → Finset V)
    (hcover : ∀ v ∈ I.closure I.edges, ∃ i, v ∈ C i)
    (hchain : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, I.Requires u v ∨ I.Requires v u)
    (hsub : ∀ i, C i ⊆ I.closure I.edges) :
    I.reachableClosures.card ≤ ((I.closure I.edges).card + 1) ^ w := by
  sorry

end LeanLab.DirectedSteiner
