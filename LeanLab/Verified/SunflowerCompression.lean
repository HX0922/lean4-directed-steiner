module

public import LeanLab.Verified.SteinerSharing

/-!
# Safe sunflower core factoring and prerequisite-dominance compression

1. **Petal-deletion counterexample**: Deleting a single petal arc from a unit-weight
   sunflower `{c, aᵢ} → t` sharing the same core `c` and head `t` can destroy feasibility
   (or strictly increase `OPT`) whenever that petal is the only reachable one.
2. **Safe sunflower core factoring (`factorCore`)**: Instead of deleting petals, factor
   the shared core `C` of any family `B ⊆ I.edges` with common head `H` (`C ⊆ tail e`,
   `head e = H` for all `e ∈ B`) through a fresh auxiliary vertex `none : Option V`:
   - petal arcs `some e` (`e ∈ B`): `(tail e \ C) → {none}` keeping original weight `w e`;
   - one core-join arc `none`: `C ∪ {none} → H` with weight `0`.
   This strictly preserves `optimum` for arbitrary nonnegative weights, overlapping
   petals, multi-heads, and cycles, while collapsing all single-petal multi-tail arcs
   in `B` into single-tail arcs plus one shared core-join arc.
3. **Safe prerequisite-dominance deletion (`dominance_delete_optimum_eq`)**: If `e₂ ≠ e₁`
   has `head e₁ ⊆ head e₂`, `weight e₂ ≤ weight e₁`, and every input of `e₂` is required
   by some input of `e₁` (in the sense of `SteinerSharing.Requires`), deleting `e₁`
   strictly preserves `optimum` even in the presence of cycles.
-/

@[expose] public section

namespace LeanLab.DirectedSteiner

open Finset

/-! ## Part 1: Counterexample showing naive sunflower petal deletion is unsafe -/

/-- Two unit-weight hyperarcs `{0, 1} → {3}` and `{0, 2} → {3}` sharing core `{0}` and
head `{3}`. Core `0` and petal `1` are sources; petal `2` is unreachable. -/
def sunflowerCounterexample : DirectedSteiner ℕ ℕ where
  edges := {1, 2}
  tail e := if e = 1 then {0, 1} else {0, 2}
  head _ := {3}
  weight _ := 1
  sources := {0, 1}
  targets := {3}

theorem sunflowerCounterexample_optimum :
    sunflowerCounterexample.optimum = (1 : ℕ) := by decide

theorem sunflowerCounterexample_delete_petal_infeasible :
    ({ sunflowerCounterexample with edges := sunflowerCounterexample.edges.erase 1 }).optimum =
      ⊤ := by decide

/-- A cost-nonincreasing transfer of feasible selections also compares the optima,
including the case where the original selection family is empty. -/
private theorem optimum_le_of_transfer {V E V' E' : Type*}
    [DecidableEq V] [DecidableEq E] [DecidableEq V'] [DecidableEq E']
    (I : DirectedSteiner V E) (J : DirectedSteiner V' E')
    (transfer : ∀ F, J.Feasible F → ∃ G, I.Feasible G ∧ I.cost G ≤ J.cost F) :
    I.optimum ≤ J.optimum := by
  apply Finset.le_min
  intro n hn
  obtain ⟨F, hF, rfl⟩ := mem_image.mp hn
  obtain ⟨G, hG, hcost⟩ := transfer F ((J.mem_solutions F).mp hF)
  exact (Finset.min_le (mem_image_of_mem _ ((I.mem_solutions G).mpr hG))).trans
    (WithTop.coe_le_coe.mpr hcost)

/-! ## Part 2: OPT-preserving sunflower core factoring -/

section FactorCore

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- Factor out a shared core `C` from a subset `B` of edges sharing common head `H`,
routing petals `(tail e) \ C` into fresh auxiliary vertex `none : Option V` (preserving
each edge's original weight) and joining `C ∪ {none} → H` at weight `0`. -/
def factorCore (I : DirectedSteiner V E) (B : Finset E) (C H : Finset V) :
    DirectedSteiner (Option V) (Option E) where
  edges := insert none (I.edges.image some)
  tail
    | none => insert none (C.image some)
    | some e => if e ∈ B then ((I.tail e) \ C).image some else (I.tail e).image some
  head
    | none => H.image some
    | some e => if e ∈ B then {none} else (I.head e).image some
  weight
    | none => 0
    | some e => I.weight e
  sources := I.sources.image some
  targets := I.targets.image some

private theorem factorCore_cost_image (I : DirectedSteiner V E) (B : Finset E)
    (C H : Finset V) (F : Finset E) :
    (I.factorCore B C H).cost (F.image some) = I.cost F := by
  rw [cost, Finset.sum_image (fun a _ b _ h => Option.some.inj h)]
  rfl

theorem factorCore_forward (I : DirectedSteiner V E) {B : Finset E} {C H : Finset V}
    (hC : ∀ e ∈ B, C ⊆ I.tail e) (hH : ∀ e ∈ B, I.head e = H)
    {F : Finset E} (hf : I.Feasible F) :
    ∃ F', (I.factorCore B C H).Feasible F' ∧
      (I.factorCore B C H).cost F' ≤ I.cost F := by
  let J := I.factorCore B C H
  let F' : Finset (Option E) := insert none (F.image some)
  have hsub : F' ⊆ J.edges :=
    insert_subset_insert _ (image_subset_image hf.1)
  have liftReach : ∀ v, I.Reach F v → J.Reach F' (some v) := by
    intro v hv
    induction hv with
    | source hs => exact .source (mem_image_of_mem _ hs)
    | @fire e v he _ hv ih =>
      have he' : some e ∈ F' := mem_insert_of_mem (mem_image_of_mem _ he)
      by_cases hb : e ∈ B
      · have hz : J.Reach F' none := by
          refine Reach.fire (e := some e) he' ?_ ?_
          · intro u hu
            have hu' : u ∈ ((I.tail e) \ C).image some := by
              simpa [J, factorCore, hb] using hu
            obtain ⟨u, hup, rfl⟩ := mem_image.mp hu'
            exact ih u (mem_sdiff.mp hup).1
          · simp [J, factorCore, hb]
        refine Reach.fire (e := none) (mem_insert_self _ _) ?_ ?_
        · intro u hu
          rcases mem_insert.mp hu with rfl | hu'
          · exact hz
          · obtain ⟨u, huC, rfl⟩ := mem_image.mp hu'
            exact ih u (hC e hb huC)
        · exact mem_image_of_mem _ (hH e hb ▸ hv)
      · refine Reach.fire (e := some e) he' ?_ ?_
        · intro u hu
          have hu' : u ∈ (I.tail e).image some := by
            simpa [J, factorCore, hb] using hu
          obtain ⟨u, huTail, rfl⟩ := mem_image.mp hu'
          exact ih u huTail
        · simpa [J, factorCore, hb] using mem_image_of_mem (some : V → Option V) hv
  refine ⟨F', ⟨hsub, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
    exact liftReach v (hf.2 v hv)
  · have hnone : none ∉ F.image some := by simp
    change J.cost (insert none (F.image some)) ≤ I.cost F
    rw [cost, sum_insert hnone]
    change 0 + J.cost (F.image some) ≤ I.cost F
    rw [zero_add, I.factorCore_cost_image]

theorem factorCore_backward (I : DirectedSteiner V E) {B : Finset E} {C H : Finset V}
    (hC : ∀ e ∈ B, C ⊆ I.tail e) (hH : ∀ e ∈ B, I.head e = H)
    {F' : Finset (Option E)} (hf' : (I.factorCore B C H).Feasible F') :
    ∃ F, I.Feasible F ∧ I.cost F ≤ (I.factorCore B C H).cost F' := by
  let J := I.factorCore B C H
  let F := I.edges.filter fun e => some e ∈ F'
  have mem_F {e : E} (he : some e ∈ F') : e ∈ F := by
    have heI : e ∈ I.edges := by
      simpa [factorCore, mem_image] using hf'.1 he
    exact mem_filter.mpr ⟨heI, he⟩
  -- Reaching the fresh vertex certifies one paid petal with reachable inputs.
  -- Reaching an original vertex certifies its reachability in the projected selection.
  have key : ∀ x : Option V, J.Reach F' x →
      (match x with
        | none => ∃ e ∈ B, e ∈ F ∧ ∀ u ∈ I.tail e \ C, I.Reach F u
        | some v => I.Reach F v) := by
    intro x hx
    induction hx with
    | source hs =>
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hs
      exact .source hv
    | @fire e' x he' _ hv ih =>
      cases e' with
      | none =>
        obtain ⟨v, hvH, rfl⟩ := mem_image.mp hv
        have hz : none ∈ J.tail none := mem_insert_self _ _
        obtain ⟨e, hb, he, hpetal⟩ := ih none hz
        refine Reach.fire he ?_ ((hH e hb).symm ▸ hvH)
        intro u hu
        rw [← union_sdiff_of_subset (hC e hb)] at hu
        rcases mem_union.mp hu with huC | huP
        · exact ih (some u) (mem_insert_of_mem (mem_image_of_mem _ huC))
        · exact hpetal u huP
      | some e =>
        by_cases hb : e ∈ B
        · have hx : x = none := by simpa [J, factorCore, hb] using hv
          subst x
          refine ⟨e, hb, mem_F he', ?_⟩
          intro u hu
          have hmem : some u ∈ J.tail (some e) := by
            simpa [J, factorCore, hb] using mem_image_of_mem (some : V → Option V) hu
          exact ih (some u) hmem
        · have hx : x ∈ (I.head e).image some := by
            simpa [J, factorCore, hb] using hv
          obtain ⟨v, hvHead, rfl⟩ := mem_image.mp hx
          refine Reach.fire (mem_F he') ?_ hvHead
          intro u hu
          have hmem : some u ∈ J.tail (some e) := by
            simpa [J, factorCore, hb] using mem_image_of_mem (some : V → Option V) hu
          exact ih (some u) hmem
  refine ⟨F, ⟨filter_subset _ _, ?_⟩, ?_⟩
  · intro t ht
    exact key (some t) (hf'.2 _ (mem_image_of_mem _ ht))
  · have himg : F.image some ⊆ F' := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp he).2
    calc
      I.cost F = J.cost (F.image some) := (I.factorCore_cost_image B C H F).symm
      _ ≤ J.cost F' := sum_le_sum_of_subset himg

/-- Safe sunflower core factoring preserves exact `optimum` (allowing cycles, overlapping
petals, multi-heads, and arbitrary nonnegative weights). -/
theorem factorCore_optimum_eq (I : DirectedSteiner V E) {B : Finset E} {C H : Finset V}
    (hC : ∀ e ∈ B, C ⊆ I.tail e) (hH : ∀ e ∈ B, I.head e = H) :
    (I.factorCore B C H).optimum = I.optimum := by
  apply le_antisymm
  · exact optimum_le_of_transfer _ _ fun _ hf => I.factorCore_forward hC hH hf
  · exact optimum_le_of_transfer _ _ fun _ hf => I.factorCore_backward hC hH hf

/-- Multi-tail edge count reduction: every arc `e ∈ B` whose petal `(tail e) \ C` has size
at most `1` becomes single-tail in `factorCore`, leaving at most one new multi-tail join
arc `none`. -/
theorem factorCore_multiTail_card_le (I : DirectedSteiner V E) {B : Finset E} {C H : Finset V}
    (hB : B ⊆ I.edges) (hpetals : ∀ e ∈ B, ((I.tail e) \ C).card ≤ 1) :
    ((I.factorCore B C H).edges.filter fun e => 2 ≤ ((I.factorCore B C H).tail e).card).card ≤
      ((I.edges \ B).filter fun e => 2 ≤ (I.tail e).card).card + 1 := by
  let J := I.factorCore B C H
  let A := (I.edges \ B).filter fun e => 2 ≤ (I.tail e).card
  have hsub : (J.edges.filter fun e => 2 ≤ (J.tail e).card) ⊆ insert none (A.image some) := by
    intro x hx
    obtain ⟨hxE, hxTail⟩ := mem_filter.mp hx
    cases x with
    | none => exact mem_insert_self _ _
    | some e =>
      have he : e ∈ I.edges := by simpa [J, factorCore, mem_image] using hxE
      rw [← union_sdiff_of_subset hB] at he
      rcases mem_union.mp he with hb | heRest
      · have hlarge : 2 ≤ ((I.tail e \ C).image some).card := by
          simpa [J, factorCore, hb] using hxTail
        have hsmall : ((I.tail e \ C).image some).card ≤ 1 :=
          card_image_le.trans (hpetals e hb)
        omega
      · have hn := (mem_sdiff.mp heRest).2
        have hlarge : 2 ≤ ((I.tail e).image some).card := by
          simpa [J, factorCore, hn] using hxTail
        exact mem_insert_of_mem (mem_image_of_mem _
          (mem_filter.mpr ⟨heRest, hlarge.trans card_image_le⟩))
  calc
    _ ≤ (insert none (A.image some)).card := card_le_card hsub
    _ ≤ (A.image some).card + 1 := card_insert_le _ _
    _ ≤ A.card + 1 := Nat.add_le_add_right card_image_le _

end FactorCore

/-! ## Part 3: OPT-preserving prerequisite-dominance edge deletion -/

section DominanceDeletion

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- `e₂` dominates `e₁` if `e₂` is another available edge with at least the same outputs,
no higher cost, and every input of `e₂` is required by some input of `e₁`. -/
def Dominates (I : DirectedSteiner V E) (e₂ e₁ : E) : Prop :=
  e₂ ∈ I.edges ∧ e₂ ≠ e₁ ∧ I.head e₁ ⊆ I.head e₂ ∧ I.weight e₂ ≤ I.weight e₁ ∧
    ∀ v ∈ I.tail e₂, ∃ u ∈ I.tail e₁, I.Requires u v

/-- Replacing a dominated edge in a rooted sequence preserves a rooted prefix, all
its available vertices, and its cost bound. The prerequisite implications are used
on the replacement prefix before the next edge is appended. -/
private theorem dominance_replace_rooted (I : DirectedSteiner V E) {e₁ e₂ : E}
    (hdom : I.Dominates e₂ e₁) {G : Finset E} (hr : I.Rooted G) (hG : G ⊆ I.edges) :
    ∃ K, K ⊆ I.edges.erase e₁ ∧ I.Rooted K ∧
      I.available G ⊆ I.available K ∧ I.cost K ≤ I.cost G := by
  obtain ⟨he₂, hne, hhead, hprice, hreq⟩ := hdom
  induction hr with
  | empty => exact ⟨∅, empty_subset _, .empty, Subset.rfl, le_rfl⟩
  | @add G e _ fresh ready ih =>
    obtain ⟨he, hG'⟩ := insert_subset_iff.mp hG
    obtain ⟨K, hK, hroot, havail, hcost⟩ := ih hG'
    have hstep : ∃ f ∈ I.edges.erase e₁, I.head e ⊆ I.head f ∧
        I.weight f ≤ I.weight e ∧ I.tail f ⊆ I.available K := by
      by_cases h : e = e₁
      · subst e
        refine ⟨e₂, mem_erase.mpr ⟨hne, he₂⟩, hhead, hprice, ?_⟩
        intro v hv
        obtain ⟨u, hu, huv⟩ := hreq v hv
        have hreach := huv K (hK.trans (erase_subset _ _))
          (hroot.reach u (havail (ready hu)))
        exact hroot.closure_eq ▸ (I.mem_closure K).mpr hreach
      · exact ⟨e, mem_erase.mpr ⟨h, he⟩, Subset.rfl, le_rfl, ready.trans havail⟩
    obtain ⟨f, hf, hhead', hprice', hready⟩ := hstep
    have hroot' : I.Rooted (insert f K) := by
      by_cases hfK : f ∈ K
      · rwa [insert_eq_of_mem hfK]
      · exact .add hroot hfK hready
    refine ⟨insert f K, insert_subset_iff.mpr ⟨hf, hK⟩, hroot', ?_, ?_⟩
    · intro v hv
      rw [available, biUnion_insert, ← union_assoc, union_right_comm] at hv
      rcases mem_union.mp hv with hold | hnew
      · exact available_mono (subset_insert _ _) (havail hold)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨f, mem_insert_self _ _, hhead' hnew⟩)
    · have hpay : I.cost (insert f K) ≤ I.weight f + I.cost K := by
        by_cases hfK : f ∈ K
        · rw [insert_eq_of_mem hfK]
          exact Nat.le_add_left _ _
        · simp [cost, hfK]
      calc
        _ ≤ I.weight f + I.cost K := hpay
        _ ≤ I.weight e + I.cost G := Nat.add_le_add hprice' hcost
        _ = _ := by simp [cost, fresh]

omit [DecidableEq V] [DecidableEq E] in
private theorem reach_with_edges_iff (I : DirectedSteiner V E) (S F : Finset E) (v : V) :
    ({ I with edges := S }).Reach F v ↔ I.Reach F v := by
  constructor
  · intro h
    induction h with
    | source hs => exact .source hs
    | fire he _ hv ih => exact .fire he ih hv
  · intro h
    induction h with
    | source hs => exact .source hs
    | fire he _ hv ih => exact .fire he ih hv

theorem dominance_delete_backward (I : DirectedSteiner V E) {e₁ e₂ : E}
    (hdom : I.Dominates e₂ e₁) {F : Finset E} (hf : I.Feasible F) :
    ∃ F', ({ I with edges := I.edges.erase e₁ }).Feasible F' ∧
      ({ I with edges := I.edges.erase e₁ }).cost F' ≤ I.cost F := by
  obtain ⟨hsub, hroot, _⟩ := I.active_spec F
  obtain ⟨K, hK, hroot', havail, hcost⟩ :=
    I.dominance_replace_rooted hdom hroot (hsub.trans hf.1)
  refine ⟨K, ⟨hK, ?_⟩, hcost.trans (sum_le_sum_of_subset hsub)⟩
  intro t ht
  have hreach := hroot'.reach t (havail ((I.mem_closure F).mpr (hf.2 t ht)))
  exact (I.reach_with_edges_iff (I.edges.erase e₁) K t).mpr hreach

/-- Deleting a prerequisite-dominated hyperarc strictly preserves `optimum`, even with
cycles (using `Rooted (I.active F)` so replacement cannot introduce cyclic self-support). -/
theorem dominance_delete_optimum_eq (I : DirectedSteiner V E) {e₁ e₂ : E}
    (hdom : I.Dominates e₂ e₁) :
    ({ I with edges := I.edges.erase e₁ }).optimum = I.optimum := by
  apply le_antisymm
  · exact optimum_le_of_transfer _ _ fun _ hf => I.dominance_delete_backward hdom hf
  · apply optimum_le_of_transfer
    intro F hf
    refine ⟨F, ⟨hf.1.trans (erase_subset _ _), ?_⟩, le_rfl⟩
    intro t ht
    exact (I.reach_with_edges_iff (I.edges.erase e₁) F t).mp (hf.2 t ht)

end DominanceDeletion

end LeanLab.DirectedSteiner
