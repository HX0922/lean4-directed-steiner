module

public import LeanLab.Verified.DirectedSteiner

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

@[expose] public section

namespace LeanLab.DirectedSteiner

open Finset

variable {V E : Type*}

/-! ## L4: Closure characterization (MSO basis) -/

theorem reach_iff_forall_closed (I : DirectedSteiner V E) (F : Finset E) (v : V) :
    I.Reach F v ↔
      ∀ X : Set V, ↑I.sources ⊆ X →
        (∀ e ∈ F, ↑(I.tail e) ⊆ X → ↑(I.head e) ⊆ X) → v ∈ X := by
  constructor
  · intro h X hs hc
    exact h.mem_of_closed hs hc
  · intro h
    refine h {u | I.Reach F u} (fun _ hs => Reach.source hs) ?_
    intro e he hin u hu
    exact Reach.fire he (fun w hw => hin hw) hu

theorem connects_iff_forall_closed (I : DirectedSteiner V E) (F : Finset E) :
    I.Connects F ↔
      ∀ X : Set V, ↑I.sources ⊆ X →
        (∀ e ∈ F, ↑(I.tail e) ⊆ X → ↑(I.head e) ⊆ X) → ↑I.targets ⊆ X := by
  constructor
  · intro h X hs hc t ht
    exact (reach_iff_forall_closed I F t).mp (h t ht) X hs hc
  · intro h t ht
    exact (reach_iff_forall_closed I F t).mpr (fun X hs hc => h X hs hc ht)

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
  rcases e' with e | ⟨e, v⟩ <;> simp [hubReduction]

theorem hubReduction_tail_card_le_one (I : DirectedSteiner V E)
    (hsingle : ∀ e ∈ I.edges, (I.tail e).card ≤ 1) {e' : E ⊕ (E × V)}
    (he' : e' ∈ I.hubReduction.edges) : (I.hubReduction.tail e').card ≤ 1 := by
  rcases e' with e | ⟨e, v⟩
  · have hUnf : Sum.inl e ∈ I.edges.image Sum.inl ∪
        I.edges.biUnion (fun e => (I.head e).image fun v => Sum.inr (e, v)) := he'
    have he : e ∈ I.edges := by
      rcases Finset.mem_union.mp hUnf with h | h
      · obtain ⟨e₀, he₀, heq⟩ := Finset.mem_image.mp h
        exact Sum.inl.inj heq ▸ he₀
      · obtain ⟨e₀, _, h⟩ := Finset.mem_biUnion.mp h
        obtain ⟨v₀, _, hv⟩ := Finset.mem_image.mp h
        exact absurd hv (by simp)
    calc (I.hubReduction.tail (Sum.inl e)).card
        = ((I.tail e).image Sum.inl).card := rfl
      _ ≤ (I.tail e).card := Finset.card_image_le
      _ ≤ 1 := hsingle e he
  · simp [hubReduction]

theorem hubReduction_forward (I : DirectedSteiner V E) {F : Finset E} (hf : I.Feasible F) :
    ∃ F', I.hubReduction.Feasible F' ∧ I.hubReduction.cost F' ≤ I.cost F := by
  set F' : Finset (E ⊕ (E × V)) :=
    F.image Sum.inl ∪ F.biUnion (fun e => (I.head e).image fun v => Sum.inr (e, v)) with hF'def
  have hreach : ∀ v, I.Reach F v → I.hubReduction.Reach F' (Sum.inl v) := by
    intro v hv
    induction hv with
    | source hs => exact Reach.source (Finset.mem_image_of_mem _ hs)
    | @fire e v he ready hv ih =>
      have hHub : I.hubReduction.Reach F' (Sum.inr e) := by
        refine Reach.fire (e := Sum.inl e) (F := F') ?_ ?_ ?_
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
        · intro u hu
          obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
          exact ih u₀ hu₀
        · exact Finset.mem_singleton_self _
      refine Reach.fire (e := Sum.inr (e, v)) (F := F') ?_ ?_ ?_
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨e, he, Finset.mem_image_of_mem _ hv⟩)
      · intro u hu
        have hu' : u ∈ ({Sum.inr e} : Finset (V ⊕ E)) := by
          simpa [hubReduction] using hu
        rw [Finset.mem_singleton] at hu'
        subst hu'
        exact hHub
      · exact Finset.mem_singleton_self _
  refine ⟨F', ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hf.1 he))
    · obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨e, hf.1 he, Finset.mem_image_of_mem _ hv⟩)
  · intro t ht
    obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp ht
    exact hreach t₀ (hf.2 t₀ ht₀)
  · have hdisj : Disjoint (F.image Sum.inl)
        (F.biUnion fun e => (I.head e).image fun v => Sum.inr (e, v)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨e', _, hy⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨v', _, hv'⟩ := Finset.mem_image.mp hy
      exact absurd hv' (by simp)
    have hA : ∑ x ∈ F.image Sum.inl, I.hubReduction.weight x = I.cost F := by
      rw [Finset.sum_image (s := F) (g := Sum.inl) (f := I.hubReduction.weight)
        (fun a _ b _ h => Sum.inl.inj h)]
      rfl
    have hB : ∑ x ∈ F.biUnion (fun e => (I.head e).image fun v => Sum.inr (e, v)),
        I.hubReduction.weight x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      obtain ⟨e, _, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
      rfl
    have hcost : I.hubReduction.cost F' = I.cost F := by
      change ∑ x ∈ F', I.hubReduction.weight x = I.cost F
      rw [hF'def, Finset.sum_union hdisj, hA, hB, add_zero]
    exact hcost.le

theorem hubReduction_backward (I : DirectedSteiner V E) {F' : Finset (E ⊕ (E × V))}
    (hf' : I.hubReduction.Feasible F') :
    ∃ F, I.Feasible F ∧ I.cost F ≤ I.hubReduction.cost F' := by
  let F : Finset E :=
    F'.biUnion fun x => match x with
      | Sum.inl e => {e}
      | Sum.inr _ => ∅
  have mem_F : ∀ e : E, e ∈ F ↔ Sum.inl e ∈ F' := by
    intro e
    simp only [F, Finset.mem_biUnion]
    constructor
    · rintro ⟨x, hx, hmem⟩
      rcases x with e' | ⟨e', v⟩
      · rw [Finset.mem_singleton] at hmem
        simpa [hmem] using hx
      · simp at hmem
    · intro h
      exact ⟨Sum.inl e, h, Finset.mem_singleton_self e⟩
  have inl_edges : ∀ {e : E}, Sum.inl e ∈ I.hubReduction.edges → e ∈ I.edges := by
    intro e h
    have hU : Sum.inl e ∈ I.edges.image Sum.inl ∪
        I.edges.biUnion (fun e => (I.head e).image fun v => Sum.inr (e, v)) := h
    rcases Finset.mem_union.mp hU with h1 | h1
    · obtain ⟨e₀, he₀, heq⟩ := Finset.mem_image.mp h1
      exact Sum.inl.inj heq ▸ he₀
    · obtain ⟨e₀, _, h2⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨v₀, _, hv⟩ := Finset.mem_image.mp h2
      exact absurd hv (by simp)
  have inr_mem_head : ∀ {e : E} {v : V},
      Sum.inr (e, v) ∈ I.hubReduction.edges → v ∈ I.head e := by
    intro e v h
    have hU : Sum.inr (e, v) ∈ I.edges.image Sum.inl ∪
        I.edges.biUnion (fun e => (I.head e).image fun v => Sum.inr (e, v)) := h
    rcases Finset.mem_union.mp hU with h1 | h1
    · obtain ⟨e₀, _, hv⟩ := Finset.mem_image.mp h1
      exact absurd hv (by simp)
    · obtain ⟨e₀, _, h2⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨v₀, hv₀, hv⟩ := Finset.mem_image.mp h2
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact hv₀
  have key : ∀ x : V ⊕ E, I.hubReduction.Reach F' x →
      (match x with
        | Sum.inl v => I.Reach F v
        | Sum.inr e => (∀ u ∈ I.tail e, I.Reach F u) ∧ Sum.inl e ∈ F') := by
    intro x hx
    induction hx with
    | source hs =>
      obtain ⟨s, hsI, hsEq⟩ := Finset.mem_image.mp hs
      subst hsEq
      exact Reach.source hsI
    | @fire e' x he' ready hv ih =>
      rcases e' with e | ⟨e, v⟩
      · have hx_eq : x = Sum.inr e := by simpa [hubReduction] using hv
        subst hx_eq
        refine ⟨?_, he'⟩
        intro u hu
        exact ih (Sum.inl u) (Finset.mem_image_of_mem _ hu)
      · have hx_eq : x = Sum.inl v := by simpa [hubReduction] using hv
        have htail : Sum.inr e ∈ I.hubReduction.tail (Sum.inr (e, v)) := by
          simp [hubReduction]
        obtain ⟨htails, hmem⟩ := ih (Sum.inr e) htail
        have hvhead : v ∈ I.head e := inr_mem_head (hf'.1 he')
        subst hx_eq
        exact Reach.fire ((mem_F e).mpr hmem) htails hvhead
  have hsub : F ⊆ I.edges := by
    intro e he
    exact inl_edges (hf'.1 ((mem_F e).mp he))
  have hconn : I.Connects F := by
    intro t ht
    have hreach := hf'.2 (Sum.inl t) (Finset.mem_image_of_mem _ ht)
    exact key (Sum.inl t) hreach
  have hcost : I.cost F ≤ I.hubReduction.cost F' := by
    have hsubimg : F.image Sum.inl ⊆ F' := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact (mem_F e).mp he
    have hsum : ∑ x ∈ F.image Sum.inl, I.hubReduction.weight x = I.cost F := by
      rw [Finset.sum_image (s := F) (g := Sum.inl) (f := I.hubReduction.weight)
        (fun a _ b _ h => Sum.inl.inj h)]
      rfl
    calc I.cost F = ∑ x ∈ F.image Sum.inl, I.hubReduction.weight x := hsum.symm
      _ ≤ ∑ x ∈ F', I.hubReduction.weight x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubimg (fun x _ _ => Nat.zero_le _)
      _ = I.hubReduction.cost F' := rfl
  exact ⟨F, ⟨hsub, hconn⟩, hcost⟩

/-- L2: Hub reduction preserves the exact optimum. -/
theorem hubReduction_optimum_eq (I : DirectedSteiner V E) :
    I.hubReduction.optimum = I.optimum := by
  apply le_antisymm
  · apply Finset.le_min
    intro m hm
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨F', hf', hcost⟩ := I.hubReduction_forward ((I.mem_solutions G).mp hG)
    refine le_trans (Finset.min_le (Finset.mem_image_of_mem _
      ((I.hubReduction.mem_solutions F').mpr hf'))) ?_
    exact WithTop.coe_le_coe.mpr hcost
  · apply Finset.le_min
    intro m hm
    obtain ⟨F', hF', rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨F, hf, hcost⟩ := I.hubReduction_backward
      ((I.hubReduction.mem_solutions F').mp hF')
    refine le_trans (Finset.min_le (Finset.mem_image_of_mem _
      ((I.mem_solutions F).mpr hf))) ?_
    exact WithTop.coe_le_coe.mpr hcost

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
  have h : (I.splitTailStep e₀ a b).tail none = ({some a, some b} : Finset (Option V)) := by
    simp [splitTailStep]
  rw [h]
  exact Finset.card_le_two

theorem splitTailStep_target_tail_card (I : DirectedSteiner V E) {e₀ : E} {a b : V}
    (ha : a ∈ I.tail e₀) (hb : b ∈ I.tail e₀) (hab : a ≠ b) :
    ((I.splitTailStep e₀ a b).tail (some e₀)).card + 1 = (I.tail e₀).card := by
  have htail : (I.splitTailStep e₀ a b).tail (some e₀) =
      insert none ((((I.tail e₀).erase a).erase b).image (some : V → Option V)) := by
    simp [splitTailStep]
  have hmemB : b ∈ (I.tail e₀).erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hcA : ((I.tail e₀).erase a).card + 1 = (I.tail e₀).card :=
    Finset.card_erase_add_one ha
  have hcB : (((I.tail e₀).erase a).erase b).card + 1 = ((I.tail e₀).erase a).card :=
    Finset.card_erase_add_one hmemB
  have hnone : none ∉ ((((I.tail e₀).erase a).erase b).image (some : V → Option V)) := by
    simp
  have himg : ((((I.tail e₀).erase a).erase b).image (some : V → Option V)).card =
      (((I.tail e₀).erase a).erase b).card :=
    Finset.card_image_of_injective _ (fun x y h => Option.some.inj h)
  rw [htail, Finset.card_insert_of_notMem hnone, himg]
  omega

theorem splitTailStep_forward (I : DirectedSteiner V E) {e₀ : E} {a b : V}
    (ha : a ∈ I.tail e₀) (hb : b ∈ I.tail e₀) {F : Finset E} (hf : I.Feasible F) :
    ∃ F', (I.splitTailStep e₀ a b).Feasible F' ∧
      (I.splitTailStep e₀ a b).cost F' ≤ I.cost F := by
  let S := I.splitTailStep e₀ a b
  set F' : Finset (Option E) := F.image some ∪ (if e₀ ∈ F then {none} else ∅) with hF'def
  have hsub : F' ⊆ S.edges := by
    intro x hx
    rw [hF'def] at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      change some e ∈ insert none (I.edges.image some)
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hf.1 he))
    · by_cases he0 : e₀ ∈ F
      · rw [ite_eq_left he0] at hx
        obtain rfl := Finset.mem_singleton.mp hx
        change none ∈ insert none (I.edges.image some)
        exact Finset.mem_insert_self _ _
      · rw [ite_eq_right he0] at hx
        exact absurd hx (Finset.notMem_empty _)
  have hreach : ∀ v, I.Reach F v → S.Reach F' (some v) := by
    intro v hv
    induction hv with
    | source hs => exact Reach.source (Finset.mem_image_of_mem _ hs)
    | @fire e v he ready hv ih =>
      by_cases heq : e = e₀
      · subst heq
        have hmem_none : none ∈ F' := by
          rw [hF'def]
          exact Finset.mem_union_right _
            (by rw [ite_eq_left he]; exact Finset.mem_singleton_self none)
        have hmem_some : some e ∈ F' := by
          rw [hF'def]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
        have htail : S.tail (some e) =
            insert none ((((I.tail e).erase a).erase b).image (some : V → Option V)) := by
          simp [S, splitTailStep]
        have hnone_reach : S.Reach F' none := by
          refine Reach.fire (e := none) (F := F') hmem_none ?_ ?_
          · intro u hu
            have hu' : u ∈ ({some a, some b} : Finset (Option V)) := by
              simpa [S, splitTailStep] using hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
            rcases hu' with rfl | rfl
            · exact ih a ha
            · exact ih b hb
          · exact Finset.mem_singleton_self none
        refine Reach.fire (e := some e) (F := F') hmem_some ?_ ?_
        · intro u hu
          rw [htail] at hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hnone_reach
          · obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu'
            exact ih u₀ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₀))
        · exact Finset.mem_image_of_mem _ hv
      · have hmem_some : some e ∈ F' := by
          rw [hF'def]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
        have htail : S.tail (some e) = (I.tail e).image some := by
          simp [S, splitTailStep, heq]
        refine Reach.fire (e := some e) (F := F') hmem_some ?_ ?_
        · intro u hu
          rw [htail] at hu
          obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
          exact ih u₀ hu₀
        · exact Finset.mem_image_of_mem _ hv
  have hdisj : Disjoint (F.image some)
      ((if e₀ ∈ F then ({none} : Finset (Option E)) else ∅)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
    by_cases he0 : e₀ ∈ F
    · rw [ite_eq_left he0, Finset.mem_singleton] at hy
      exact absurd hy (by simp)
    · rw [ite_eq_right he0] at hy
      exact absurd hy (Finset.notMem_empty _)
  have hcost : S.cost F' = I.cost F := by
    have hA : ∑ x ∈ F.image some, S.weight x = I.cost F := by
      rw [Finset.sum_image (s := F) (g := some) (f := S.weight)
        (fun a _ b _ h => Option.some.inj h)]
      rfl
    have hB : ∑ x ∈ (if e₀ ∈ F then ({none} : Finset (Option E)) else ∅), S.weight x = 0 := by
      split_ifs with he0
      · simp [S, splitTailStep]
      · simp
    change ∑ x ∈ F', S.weight x = I.cost F
    rw [hF'def, Finset.sum_union hdisj, hA, hB, add_zero]
  refine ⟨F', ⟨hsub, ?_⟩, hcost.le⟩
  intro t ht
  obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp ht
  exact hreach t₀ (hf.2 t₀ ht₀)

theorem splitTailStep_backward (I : DirectedSteiner V E) {e₀ : E} {a b : V}
    (ha : a ∈ I.tail e₀) (hb : b ∈ I.tail e₀) {F' : Finset (Option E)}
    (hf' : (I.splitTailStep e₀ a b).Feasible F') :
    ∃ F, I.Feasible F ∧ I.cost F ≤ (I.splitTailStep e₀ a b).cost F' := by
  let S := I.splitTailStep e₀ a b
  let F : Finset E := F'.biUnion fun x => match x with
    | some e => {e}
    | none => ∅
  have mem_F : ∀ e : E, e ∈ F ↔ some e ∈ F' := by
    intro e
    simp only [F, Finset.mem_biUnion]
    constructor
    · rintro ⟨x, hx, hmem⟩
      cases x with
      | none => simp at hmem
      | some e' =>
        rw [Finset.mem_singleton] at hmem
        simpa [hmem] using hx
    · intro h
      exact ⟨some e, h, Finset.mem_singleton_self e⟩
  have some_edges : ∀ {e : E}, some e ∈ S.edges → e ∈ I.edges := by
    intro e h
    have hU : some e ∈ insert none (I.edges.image some) := h
    rcases Finset.mem_insert.mp hU with hnone | himg
    · exact absurd hnone (by simp)
    · obtain ⟨e₁, he₁, heq⟩ := Finset.mem_image.mp himg
      exact Option.some.inj heq ▸ he₁
  have key : ∀ x : Option V, S.Reach F' x →
      (match x with
        | none => I.Reach F a ∧ I.Reach F b
        | some v => I.Reach F v) := by
    intro x hx
    induction hx with
    | source hs =>
      obtain ⟨s, hsI, hsEq⟩ := Finset.mem_image.mp hs
      subst hsEq
      exact Reach.source hsI
    | @fire e' x he' ready hv ih =>
      cases e' with
      | none =>
        have hx_eq : x = none := by simpa [S, splitTailStep] using hv
        subst hx_eq
        have ha_mem : some a ∈ S.tail none := by simp [S, splitTailStep]
        have hb_mem : some b ∈ S.tail none := by simp [S, splitTailStep]
        exact ⟨ih (some a) ha_mem, ih (some b) hb_mem⟩
      | some e =>
        obtain ⟨v, hvhead, hx_eq⟩ := Finset.mem_image.mp hv
        subst hx_eq
        have hmem_e : e ∈ F := (mem_F e).mpr he'
        by_cases heq : e = e₀
        · subst heq
          have htail : S.tail (some e) =
              insert none ((((I.tail e).erase a).erase b).image (some : V → Option V)) := by
            simp [S, splitTailStep]
          have hnone : I.Reach F a ∧ I.Reach F b :=
            ih none (by rw [htail]; exact Finset.mem_insert_self _ _)
          refine Reach.fire hmem_e ?_ hvhead
          intro u hu
          by_cases hua : u = a
          · subst hua
            exact hnone.1
          · by_cases hub : u = b
            · subst hub
              exact hnone.2
            · have hu_erase : u ∈ ((I.tail e).erase a).erase b :=
                Finset.mem_erase.mpr ⟨hub, Finset.mem_erase.mpr ⟨hua, hu⟩⟩
              have hmem_u : some u ∈ S.tail (some e) := by
                rw [htail]
                exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu_erase)
              exact ih (some u) hmem_u
        · have htail : S.tail (some e) = (I.tail e).image some := by
            simp [S, splitTailStep, heq]
          refine Reach.fire hmem_e ?_ hvhead
          intro u hu
          have hmem_u : some u ∈ S.tail (some e) := by
            rw [htail]
            exact Finset.mem_image_of_mem _ hu
          exact ih (some u) hmem_u
  have hsub : F ⊆ I.edges := by
    intro e he
    exact some_edges (hf'.1 ((mem_F e).mp he))
  have hconn : I.Connects F := by
    intro t ht
    have hreach := hf'.2 (some t) (Finset.mem_image_of_mem _ ht)
    exact key (some t) hreach
  have hcost : I.cost F ≤ S.cost F' := by
    have hsubimg : F.image some ⊆ F' := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact (mem_F e).mp he
    have hsum : ∑ x ∈ F.image some, S.weight x = I.cost F := by
      rw [Finset.sum_image (s := F) (g := some) (f := S.weight)
        (fun a _ b _ h => Option.some.inj h)]
      rfl
    calc I.cost F = ∑ x ∈ F.image some, S.weight x := hsum.symm
      _ ≤ ∑ x ∈ F', S.weight x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubimg (fun x _ _ => Nat.zero_le _)
      _ = S.cost F' := rfl
  exact ⟨F, ⟨hsub, hconn⟩, hcost⟩

/-- L3: Splitting two inputs of any hyperarc into a zero-weight binary edge preserves OPT. -/
theorem splitTailStep_optimum_eq (I : DirectedSteiner V E) {e₀ : E} {a b : V}
    (ha : a ∈ I.tail e₀) (hb : b ∈ I.tail e₀) :
    (I.splitTailStep e₀ a b).optimum = I.optimum := by
  apply le_antisymm
  · apply Finset.le_min
    intro m hm
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hm
    have hFfeas : I.Feasible F := (I.mem_solutions F).mp hF
    have hfw := I.splitTailStep_forward (e₀ := e₀) (a := a) (b := b) ha hb hFfeas
    obtain ⟨F', hF', hcost⟩ := hfw
    have hF'sol : F' ∈ (I.splitTailStep e₀ a b).solutions :=
      ((I.splitTailStep e₀ a b).mem_solutions F').mpr hF'
    exact le_trans (Finset.min_le (Finset.mem_image_of_mem _ hF'sol))
      (WithTop.coe_le_coe.mpr hcost)
  · apply Finset.le_min
    intro m hm
    obtain ⟨F', hF', rfl⟩ := Finset.mem_image.mp hm
    have hF'feas : (I.splitTailStep e₀ a b).Feasible F' :=
      ((I.splitTailStep e₀ a b).mem_solutions F').mp hF'
    have hbw := I.splitTailStep_backward (e₀ := e₀) (a := a) (b := b) ha hb hF'feas
    obtain ⟨F, hf, hcost⟩ := hbw
    have hFsol : F ∈ I.solutions := (I.mem_solutions F).mpr hf
    exact le_trans (Finset.min_le (Finset.mem_image_of_mem _ hFsol))
      (WithTop.coe_le_coe.mpr hcost)

end TailBinarization

end LeanLab.DirectedSteiner
