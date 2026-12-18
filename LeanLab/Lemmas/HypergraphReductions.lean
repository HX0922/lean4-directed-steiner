import LeanLab.Verified.DirectedSteiner

/-!
# MSO closure characterization (L4) and OPT-preserving hypergraph reductions (L2, L3)

- **L4 (`reach_iff_forall_closed`)**: `v` is reachable iff every `F`-closed superset of
  `I.sources` contains `v`. This is the MSO-expressible characterization underlying
  Courcelle/ALS linear-time solvability on bounded-treewidth incidence graphs.
- **L2 (`hubReduction`)**: Replace every multi-head hyperarc `e : A → B` with a paid hub
  arc `A → {hub e}` of weight `w e` and zero-weight fanout arcs `{hub e} → {v}` for
  `v ∈ B`. Preserves `optimum`; when every original edge has `|tail| ≤ 1`, the result is
  an ordinary directed graph Steiner instance (`|tail| ≤ 1`, `|head| = 1`).
- **L3 (`splitTailStep`)**: Replace two distinct inputs `a, b ∈ tail e₀` of a hyperarc `e₀`
  by a fresh auxiliary vertex produced by a zero-weight binary edge `{a, b} → {aux}`.
  Preserves `optimum` while strictly decreasing `(tail e₀).card` whenever `|tail e₀| ≥ 3`,
  justifying why restricting to `|tail| ≤ 2` retains NP-hardness.
-/

namespace LeanLab.DirectedSteiner

open Finset

variable {V E : Type*}

/-! ## L4: Closure characterization (MSO basis) -/

theorem reach_iff_forall_closed (I : DirectedSteiner V E) (F : Finset E) (v : V) :
    I.Reach F v ↔
      ∀ X : Set V, ↑I.sources ⊆ X →
        (∀ e ∈ F, ↑(I.tail e) ⊆ X → ↑(I.head e) ⊆ X) → v ∈ X := by
  sorry

theorem connects_iff_forall_closed (I : DirectedSteiner V E) (F : Finset E) :
    I.Connects F ↔
      ∀ X : Set V, ↑I.sources ⊆ X →
        (∀ e ∈ F, ↑(I.tail e) ⊆ X → ↑(I.head e) ⊆ X) → ↑I.targets ⊆ X := by
  sorry

/-! ## L2: Hub reduction to single-head hyperarcs (and digraphs when `|tail| ≤ 1`) -/

section HubReduction

variable [DecidableEq V] [DecidableEq E]

/-- Hub expansion: `Sum.inl v` are original vertices, `Sum.inr e` are per-edge hubs;
`Sum.inl e` pays `I.weight e` to enter `hub e`, `Sum.inr (e, v)` fans out for free. -/
def hubReduction (I : DirectedSteiner V E) : DirectedSteiner (V ⊕ E) (E ⊕ (E × V)) where
  edges :=
    I.edges.image Sum.inl ∪
      I.edges.biUnion fun e => (I.head e).image fun v => Sum.inr (e, v)
  tail
    | Sum.inl e => (I.tail e).image Sum.inl
    | Sum.inr (e, _) => {Sum.inr e}
  head
    | Sum.inl e => {Sum.inr e}
    | Sum.inr (_, v) => {Sum.inl v}
  weight
    | Sum.inl e => I.weight e
    | Sum.inr _ => 0
  sources := I.sources.image Sum.inl
  targets := I.targets.image Sum.inl

theorem hubReduction_head_card (I : DirectedSteiner V E) {e' : E ⊕ (E × V)}
    (he' : e' ∈ I.hubReduction.edges) : (I.hubReduction.head e').card = 1 := by
  sorry

theorem hubReduction_tail_card_le_one (I : DirectedSteiner V E)
    (hsingle : ∀ e ∈ I.edges, (I.tail e).card ≤ 1) {e' : E ⊕ (E × V)}
    (he' : e' ∈ I.hubReduction.edges) : (I.hubReduction.tail e').card ≤ 1 := by
  sorry

theorem hubReduction_forward (I : DirectedSteiner V E) {F : Finset E} (hf : I.Feasible F) :
    ∃ F', I.hubReduction.Feasible F' ∧ I.hubReduction.cost F' ≤ I.cost F := by
  sorry

theorem hubReduction_backward (I : DirectedSteiner V E) {F' : Finset (E ⊕ (E × V))}
    (hf' : I.hubReduction.Feasible F') :
    ∃ F, I.Feasible F ∧ I.cost F ≤ I.hubReduction.cost F' := by
  sorry

/-- L2: Hub reduction preserves the exact optimum. -/
theorem hubReduction_optimum_eq (I : DirectedSteiner V E) :
    I.hubReduction.optimum = I.optimum := by
  sorry

end HubReduction

/-! ## L3: Single-step tail binarization preserving OPT -/

section TailBinarization

variable [DecidableEq V] [DecidableEq E]

/-- Replace inputs `a, b` of `e₀` with a fresh auxiliary vertex `none : Option V`
produced by a zero-weight binary edge `none : Option E` with tail `{some a, some b}`. -/
def splitTailStep (I : DirectedSteiner V E) (e₀ : E) (a b : V) :
    DirectedSteiner (Option V) (Option E) where
  edges := insert none (I.edges.image some)
  tail
    | none => {some a, some b}
    | some e =>
      if e = e₀ then
        insert none (((I.tail e₀).erase a |>.erase b).image some)
      else
        (I.tail e).image some
  head
    | none => {none}
    | some e => (I.head e).image some
  weight
    | none => 0
    | some e => I.weight e
  sources := I.sources.image some
  targets := I.targets.image some

theorem splitTailStep_aux_tail_card (I : DirectedSteiner V E) (e₀ : E) (a b : V) :
    ((I.splitTailStep e₀ a b).tail none).card ≤ 2 := by
  sorry

theorem splitTailStep_target_tail_card (I : DirectedSteiner V E) {e₀ : E} {a b : V}
    (ha : a ∈ I.tail e₀) (hb : b ∈ I.tail e₀) (hab : a ≠ b) :
    ((I.splitTailStep e₀ a b).tail (some e₀)).card + 1 = (I.tail e₀).card := by
  sorry

theorem splitTailStep_forward (I : DirectedSteiner V E) {e₀ : E} {a b : V}
    (ha : a ∈ I.tail e₀) (hb : b ∈ I.tail e₀) {F : Finset E} (hf : I.Feasible F) :
    ∃ F', (I.splitTailStep e₀ a b).Feasible F' ∧
      (I.splitTailStep e₀ a b).cost F' ≤ I.cost F := by
  sorry

theorem splitTailStep_backward (I : DirectedSteiner V E) {e₀ : E} {a b : V}
    (ha : a ∈ I.tail e₀) (hb : b ∈ I.tail e₀) {F' : Finset (Option E)}
    (hf' : (I.splitTailStep e₀ a b).Feasible F') :
    ∃ F, I.Feasible F ∧ I.cost F ≤ (I.splitTailStep e₀ a b).cost F' := by
  sorry

/-- L3: Splitting two inputs of any hyperarc into a zero-weight binary edge preserves OPT. -/
theorem splitTailStep_optimum_eq (I : DirectedSteiner V E) {e₀ : E} {a b : V}
    (ha : a ∈ I.tail e₀) (hb : b ∈ I.tail e₀) :
    (I.splitTailStep e₀ a b).optimum = I.optimum := by
  sorry

end TailBinarization

end LeanLab.DirectedSteiner
