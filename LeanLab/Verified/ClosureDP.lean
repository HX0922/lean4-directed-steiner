module

public import LeanLab.Verified.MandatoryPoset
public import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Data.List.Induction

/-!
# Exact state-space dynamic programming over reachable closures (Situation B)

Paired with `LeanLab.Verified.MandatoryPoset.card_reachableClosures_le_pow`, this module
provides the shortest-path characterization and state-space bound underlying dynamic
programming for bounded mandatory-poset width `w`:

1. Every feasible selection `F` corresponds to a valid firing sequence `l` visiting only
   states in `I.reachableClosures` with `listCost l ≤ I.cost F`, and conversely every
   valid firing sequence reaching `I.targets` induces a feasible selection `l.toFinset`
   with `I.cost l.toFinset ≤ listCost l`.
2. Any valid firing sequence can be shortened without increasing cost to a path of
   length strictly less than `I.reachableClosures.card`.
3. Running `I.reachableClosures.card` rounds of Bellman-Ford relaxation (`closureDP`) on
   the state graph `I.reachableClosures` computes the exact optimum `I.optimum`.

The executable reference uses the powerset-based definition of `reachableClosures`
and constructs the distance table functionally.
-/

@[expose] public section

namespace LeanLab.DirectedSteiner

open Finset

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- State reached from `Y` after firing the edges of `l` sequentially. -/
def fireState (I : DirectedSteiner V E) : Finset V → List E → Finset V
  | Y, [] => Y
  | Y, e :: es => I.fireState (Y ∪ I.head e) es

/-- `l` is a valid firing sequence from state `Y` using edges in `I.edges`. -/
def ValidFireSeq (I : DirectedSteiner V E) : Finset V → List E → Prop
  | _, [] => True
  | Y, e :: es => e ∈ I.edges ∧ I.tail e ⊆ Y ∧ I.ValidFireSeq (Y ∪ I.head e) es

/-- Total weight along a firing sequence (counting repetitions if any). -/
def listCost (I : DirectedSteiner V E) (l : List E) : ℕ :=
  (l.map I.weight).sum

omit [DecidableEq E] in
private theorem fireState_append (I : DirectedSteiner V E) (Y : Finset V) (l m : List E) :
    I.fireState Y (l ++ m) = I.fireState (I.fireState Y l) m := by
  induction l generalizing Y with
  | nil => rfl
  | cons e l ih => exact ih _

omit [DecidableEq E] in
private theorem validFireSeq_append (I : DirectedSteiner V E) (Y : Finset V) (l m : List E) :
    I.ValidFireSeq Y (l ++ m) ↔ I.ValidFireSeq Y l ∧ I.ValidFireSeq (I.fireState Y l) m := by
  induction l generalizing Y with
  | nil => simp [ValidFireSeq, fireState]
  | cons e l ih => simp [ValidFireSeq, fireState, ih, and_assoc]

omit [DecidableEq V] [DecidableEq E] in
private theorem listCost_append (I : DirectedSteiner V E) (l m : List E) :
    I.listCost (l ++ m) = I.listCost l + I.listCost m := by
  simp [listCost]

private theorem sources_mem_reachableClosures (I : DirectedSteiner V E) :
    I.sources ∈ I.reachableClosures := by
  refine mem_image.mpr ⟨∅, mem_powerset.mpr (empty_subset _), ?_⟩
  rw [(Rooted.empty (I := I)).closure_eq]
  simp [available]

/-- Every single enabled step from a reachable closure stays in `I.reachableClosures`. -/
theorem step_mem_reachableClosures (I : DirectedSteiner V E) {Y : Finset V}
    (hY : Y ∈ I.reachableClosures) {e : E} (he : e ∈ I.edges) (hready : I.tail e ⊆ Y) :
    Y ∪ I.head e ∈ I.reachableClosures := by
  obtain ⟨F, hF, rfl⟩ := mem_image.mp hY
  exact mem_image.mpr ⟨insert e (I.active F), mem_powerset.mpr
    (insert_subset_iff.mpr ⟨he, (I.active_spec F).1.trans (mem_powerset.mp hF)⟩),
    I.closure_step F e hready⟩

private theorem fireState_mem_of_reachable (I : DirectedSteiner V E) {Y : Finset V}
    {l : List E} (hY : Y ∈ I.reachableClosures) (hl : I.ValidFireSeq Y l) :
    I.fireState Y l ∈ I.reachableClosures := by
  induction l generalizing Y with
  | nil => exact hY
  | cons e l ih =>
    exact ih (I.step_mem_reachableClosures hY hl.1 hl.2.1) hl.2.2

/-- Starting from `I.sources`, every state reached by a valid firing sequence lies in
`I.reachableClosures`. -/
theorem fireState_mem_reachableClosures (I : DirectedSteiner V E) {l : List E}
    (hl : I.ValidFireSeq I.sources l) :
    I.fireState I.sources l ∈ I.reachableClosures :=
  I.fireState_mem_of_reachable I.sources_mem_reachableClosures hl

private theorem rooted_to_validFireSeq (I : DirectedSteiner V E) {G : Finset E}
    (hr : I.Rooted G) (hG : G ⊆ I.edges) :
    ∃ l : List E, l.Nodup ∧ l.toFinset = G ∧ I.ValidFireSeq I.sources l ∧
      I.fireState I.sources l = I.available G ∧ I.listCost l = I.cost G := by
  induction hr with
  | empty =>
    exact ⟨[], by simp, by simp, trivial, by simp [fireState, available], by simp [listCost, cost]⟩
  | @add G e _ fresh ready ih =>
    obtain ⟨he, hsub⟩ := insert_subset_iff.mp hG
    obtain ⟨l, hnodup, hset, hl, hstate, hcost⟩ := ih hsub
    have hnot : e ∉ l := by
      intro hm
      exact fresh (hset ▸ List.mem_toFinset.mpr hm)
    refine ⟨l ++ [e], ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [List.concat_eq_append] using (List.nodup_concat l e).mpr ⟨hnot, hnodup⟩
    · rw [List.toFinset_append, hset]
      simp
    · apply (I.validFireSeq_append _ _ _).mpr
      exact ⟨hl, by simp [ValidFireSeq, hstate, he, ready]⟩
    · rw [I.fireState_append, hstate]
      change I.available G ∪ I.head e = I.available (insert e G)
      rw [available, available, biUnion_insert, ← union_assoc, union_right_comm]
    · rw [I.listCost_append, hcost]
      simp [listCost, cost, fresh, Nat.add_comm]

/-- Completeness: every feasible selection `F` yields a duplicate-free valid firing
sequence reaching `I.targets` with cost at most `I.cost F`. -/
theorem feasible_to_validFireSeq (I : DirectedSteiner V E) {F : Finset E} (hf : I.Feasible F) :
    ∃ l : List E, l.Nodup ∧ I.ValidFireSeq I.sources l ∧
      I.targets ⊆ I.fireState I.sources l ∧ I.listCost l ≤ I.cost F := by
  obtain ⟨hsub, hr, _⟩ := I.active_spec F
  obtain ⟨l, hnodup, _, hl, hstate, hcost⟩ := I.rooted_to_validFireSeq hr (hsub.trans hf.1)
  refine ⟨l, hnodup, hl, ?_, hcost.le.trans (sum_le_sum_of_subset hsub)⟩
  rw [hstate]
  exact (I.connects_iff_subset_closure F).mp hf.2

private theorem validFireSeq_toFinset_subset (I : DirectedSteiner V E) {Y : Finset V}
    {l : List E} (hl : I.ValidFireSeq Y l) : l.toFinset ⊆ I.edges := by
  induction l generalizing Y with
  | nil => simp
  | cons e l ih =>
    rw [List.toFinset_cons, insert_subset_iff]
    exact ⟨hl.1, ih hl.2.2⟩

private theorem validFireSeq_reach (I : DirectedSteiner V E) {Y : Finset V} {l : List E}
    {F : Finset E} (hl : I.ValidFireSeq Y l) (hY : ∀ v ∈ Y, I.Reach F v)
    (hsub : l.toFinset ⊆ F) : ∀ v ∈ I.fireState Y l, I.Reach F v := by
  induction l generalizing Y with
  | nil => exact hY
  | cons e l ih =>
    rw [List.toFinset_cons, insert_subset_iff] at hsub
    apply ih hl.2.2 _ hsub.2
    intro v hv
    rcases mem_union.mp hv with hold | hnew
    · exact hY v hold
    · exact .fire hsub.1 (fun u hu => hY u (hl.2.1 hu)) hnew

omit [DecidableEq V] in
private theorem cost_toFinset_le_listCost (I : DirectedSteiner V E) (l : List E) :
    I.cost l.toFinset ≤ I.listCost l := by
  induction l with
  | nil => simp [cost, listCost]
  | cons e l ih =>
    rw [List.toFinset_cons]
    by_cases he : e ∈ l.toFinset
    · rw [insert_eq_of_mem he]
      exact ih.trans (by simp [listCost])
    · rw [cost, sum_insert he]
      change I.weight e + I.cost l.toFinset ≤ I.listCost (e :: l)
      simpa [listCost] using Nat.add_le_add_left ih (I.weight e)

/-- Soundness: every valid firing sequence reaching `I.targets` yields a feasible edge set
`l.toFinset` whose cost is at most `I.listCost l`. -/
theorem validFireSeq_to_feasible (I : DirectedSteiner V E) {l : List E}
    (hl : I.ValidFireSeq I.sources l) (ht : I.targets ⊆ I.fireState I.sources l) :
    I.Feasible l.toFinset ∧ I.cost l.toFinset ≤ I.listCost l := by
  refine ⟨⟨I.validFireSeq_toFinset_subset hl, ?_⟩, I.cost_toFinset_le_listCost l⟩
  intro t ht'
  exact I.validFireSeq_reach hl (fun _ hs => .source hs) Subset.rfl t (ht ht')

/-- A firing can only enlarge a closure. Remove steps leaving it equal and bound the
remaining length by the number of reachable closures containing the starting state. -/
private theorem shorten_from (I : DirectedSteiner V E) {Y : Finset V} {l : List E}
    (hY : Y ∈ I.reachableClosures) (hl : I.ValidFireSeq Y l) :
    ∃ l' : List E, I.ValidFireSeq Y l' ∧ I.fireState Y l' = I.fireState Y l ∧
      I.listCost l' ≤ I.listCost l ∧
      l'.length < (I.reachableClosures.filter fun W => Y ⊆ W).card := by
  induction l generalizing Y with
  | nil =>
    exact ⟨[], trivial, rfl, le_rfl, card_pos.mpr ⟨Y, mem_filter.mpr ⟨hY, Subset.rfl⟩⟩⟩
  | cons e l ih =>
    let Z := Y ∪ I.head e
    have hZ : Z ∈ I.reachableClosures := I.step_mem_reachableClosures hY hl.1 hl.2.1
    obtain ⟨l', hvalid, hstate, hcost, hlen⟩ := ih hZ hl.2.2
    by_cases hsame : Z = Y
    · refine ⟨l', hsame ▸ hvalid, ?_, hcost.trans (by simp [listCost]), ?_⟩
      · change I.fireState Y l' = I.fireState Z l
        rw [hsame] at hstate ⊢
        exact hstate
      · simpa only [hsame] using hlen
    · refine ⟨e :: l', ⟨hl.1, hl.2.1, hvalid⟩, hstate, ?_, ?_⟩
      · simpa [listCost] using Nat.add_le_add_left hcost (I.weight e)
      · let A := I.reachableClosures.filter fun W => Z ⊆ W
        let B := I.reachableClosures.filter fun W => Y ⊆ W
        have hsub : A ⊆ B := by
          intro W hW
          obtain ⟨hW', hZW⟩ := mem_filter.mp hW
          exact mem_filter.mpr ⟨hW', subset_union_left.trans hZW⟩
        have hm : Y ∈ B := mem_filter.mpr ⟨hY, Subset.rfl⟩
        have hn : Y ∉ A := fun h => hsame (Subset.antisymm (mem_filter.mp h).2 subset_union_left)
        have grows : A.card < B.card := card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hn (h.symm ▸ hm)⟩)
        change l'.length < A.card at hlen
        change l'.length + 1 < B.card
        omega

/-- Cycle elimination on the closure state graph: any valid firing sequence can be
shortened to length strictly less than `I.reachableClosures.card` without increasing cost. -/
theorem validFireSeq_shorten (I : DirectedSteiner V E) {l : List E}
    (hl : I.ValidFireSeq I.sources l) :
    ∃ l' : List E, I.ValidFireSeq I.sources l' ∧
      I.fireState I.sources l' = I.fireState I.sources l ∧
      I.listCost l' ≤ I.listCost l ∧
      l'.length < I.reachableClosures.card := by
  obtain ⟨l', hvalid, hstate, hcost, hlen⟩ := I.shorten_from I.sources_mem_reachableClosures hl
  exact ⟨l', hvalid, hstate, hcost, hlen.trans_le (card_le_card (filter_subset _ _))⟩

/-! ## Executable shortest-path DP on `I.reachableClosures` -/

/-- Initial distance table on closure states: `0` at `I.sources`, `⊤` elsewhere. -/
def dpInit (I : DirectedSteiner V E) (Y : Finset V) : WithTop ℕ :=
  if Y = I.sources then 0 else ⊤

/-- One Bellman-Ford relaxation pass over all state-graph transitions `(X, e) ↦ X ∪ head e`. -/
def dpStep (I : DirectedSteiner V E) (dist : Finset V → WithTop ℕ) (Y : Finset V) : WithTop ℕ :=
  let cands : Finset (WithTop ℕ) :=
    I.reachableClosures.biUnion fun X =>
      (I.edges.filter fun e => I.tail e ⊆ X ∧ X ∪ I.head e = Y).image fun e =>
        dist X + (I.weight e : WithTop ℕ)
  min (dist Y) (cands.inf id)

/-- Iterate `dpStep` for `k` rounds from `dpInit`. -/
def dpIter (I : DirectedSteiner V E) : ℕ → Finset V → WithTop ℕ
  | 0 => I.dpInit
  | k + 1 => I.dpStep (I.dpIter k)

/-- Executable DP optimum over `I.reachableClosures` (running `|reachableClosures|` rounds). -/
def closureDP (I : DirectedSteiner V E) : WithTop ℕ :=
  (I.reachableClosures.filter fun Y => I.targets ⊆ Y).inf
    (I.dpIter I.reachableClosures.card)

private theorem dpStep_le_transition (I : DirectedSteiner V E)
    (dist : Finset V → WithTop ℕ) {X : Finset V} {e : E}
    (hX : X ∈ I.reachableClosures) (he : e ∈ I.edges) (hready : I.tail e ⊆ X) :
    I.dpStep dist (X ∪ I.head e) ≤ dist X + (I.weight e : WithTop ℕ) := by
  unfold dpStep
  exact (min_le_right _ _).trans (Finset.inf_le (f := id)
    (mem_biUnion.mpr ⟨X, hX, mem_image_of_mem _ (mem_filter.mpr ⟨he, hready, rfl⟩)⟩))

/-- Every finite entry `dpIter k Y` is witnessed by a valid firing sequence from `I.sources`
to `Y` of matching cost. -/
theorem dpIter_sound (I : DirectedSteiner V E) (k : ℕ) {Y : Finset V} {c : ℕ}
    (hc : I.dpIter k Y = (c : ℕ)) :
    ∃ l : List E, I.ValidFireSeq I.sources l ∧ I.fireState I.sources l = Y ∧
      I.listCost l = c := by
  induction k generalizing Y c with
  | zero =>
    by_cases hY : Y = I.sources
    · subst Y
      have heq : (0 : WithTop ℕ) = (c : WithTop ℕ) := by simpa [dpIter, dpInit] using hc
      exact ⟨[], trivial, rfl, WithTop.coe_injective heq⟩
    · simp [dpIter, dpInit, hY] at hc
  | succ k ih =>
    let cands := I.reachableClosures.biUnion fun X =>
      (I.edges.filter fun e => I.tail e ⊆ X ∧ X ∪ I.head e = Y).image fun e =>
        I.dpIter k X + (I.weight e : WithTop ℕ)
    change min (I.dpIter k Y) (cands.inf id) = (c : WithTop ℕ) at hc
    by_cases hprev : I.dpIter k Y ≤ cands.inf id
    · rw [min_eq_left hprev] at hc
      exact ih hc
    · rw [min_eq_right (le_of_not_ge hprev)] at hc
      have hne : cands.Nonempty := by
        by_contra h
        simp [not_nonempty_iff_eq_empty.mp h] at hc
      obtain ⟨value, hv, hval⟩ := Finset.exists_mem_eq_inf cands hne id
      obtain ⟨X, _, hXe⟩ := mem_biUnion.mp hv
      obtain ⟨e, he, heq⟩ := mem_image.mp hXe
      obtain ⟨he', hready, hnext⟩ := mem_filter.mp he
      have hsum : I.dpIter k X + (I.weight e : WithTop ℕ) = (c : WithTop ℕ) :=
        heq.trans (hval.symm.trans hc)
      have hfinite : I.dpIter k X ≠ ⊤ := by
        intro htop
        simp [htop] at hsum
      obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp hfinite
      obtain ⟨l, hl, hstate, hcost⟩ := ih hx.symm
      have hcx : x + I.weight e = c := by
        rw [← hx] at hsum
        exact WithTop.coe_injective hsum
      refine ⟨l ++ [e], (I.validFireSeq_append _ _ _).mpr ⟨hl, ?_⟩, ?_, ?_⟩
      · simp [ValidFireSeq, hstate, he', hready]
      · rw [I.fireState_append, hstate]
        exact hnext
      · rw [I.listCost_append, hcost]
        simpa [listCost] using hcx

/-- After `k` rounds, `dpIter k` upper-bounds the cost of every valid firing sequence of
length at most `k`. -/
theorem dpIter_complete (I : DirectedSteiner V E) (k : ℕ) {l : List E}
    (hl : I.ValidFireSeq I.sources l) (hlen : l.length ≤ k) :
    I.dpIter k (I.fireState I.sources l) ≤ (I.listCost l : WithTop ℕ) := by
  induction l using List.reverseRecOn generalizing k with
  | nil =>
    change I.dpIter k I.sources ≤ (0 : WithTop ℕ)
    clear hl hlen
    induction k with
    | zero => simp [dpIter, dpInit]
    | succ k ih => exact (min_le_left _ _).trans ih
  | append_singleton l e ih =>
    cases k with
    | zero => simp at hlen
    | succ k =>
      have hlen' : l.length ≤ k := by simpa using hlen
      obtain ⟨hpre, hlast⟩ := (I.validFireSeq_append _ _ _).mp hl
      have hX := I.fireState_mem_reachableClosures hpre
      calc
        _ = I.dpStep (I.dpIter k) (I.fireState I.sources l ∪ I.head e) := by
          simp only [I.fireState_append, fireState, dpIter]
        _ ≤ I.dpIter k (I.fireState I.sources l) + (I.weight e : WithTop ℕ) :=
          I.dpStep_le_transition _ hX hlast.1 hlast.2.1
        _ ≤ (I.listCost l : WithTop ℕ) + (I.weight e : WithTop ℕ) :=
          add_le_add (ih k hpre hlen') le_rfl
        _ = _ := by simp [listCost]

/-- Main DP correctness theorem: state-space shortest-path DP on `I.reachableClosures`
computes the exact Directed Steiner optimum `I.optimum`. -/
theorem closureDP_eq_optimum (I : DirectedSteiner V E) :
    I.closureDP = I.optimum := by
  apply le_antisymm
  · rw [optimum]
    apply Finset.le_min
    intro n hn
    obtain ⟨F, hF, rfl⟩ := mem_image.mp hn
    obtain ⟨l, _, hl, ht, hcost⟩ := I.feasible_to_validFireSeq ((I.mem_solutions _).mp hF)
    obtain ⟨l', hl', hstate, hcost', hlen⟩ := I.validFireSeq_shorten hl
    have hmem : I.fireState I.sources l' ∈ I.reachableClosures.filter (fun Y => I.targets ⊆ Y) :=
      mem_filter.mpr ⟨I.fireState_mem_reachableClosures hl', hstate.symm ▸ ht⟩
    calc
      I.closureDP ≤ I.dpIter I.reachableClosures.card (I.fireState I.sources l') :=
        Finset.inf_le hmem
      _ ≤ (I.listCost l' : WithTop ℕ) := I.dpIter_complete _ hl' hlen.le
      _ ≤ (I.cost F : WithTop ℕ) := WithTop.coe_le_coe.mpr (hcost'.trans hcost)
  · unfold closureDP
    apply Finset.le_inf
    intro Y hY
    by_cases htop : I.dpIter I.reachableClosures.card Y = ⊤
    · rw [htop]
      exact le_top
    · obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp htop
      obtain ⟨l, hl, hstate, hcost⟩ := I.dpIter_sound _ hc.symm
      obtain ⟨hf, hbound⟩ := I.validFireSeq_to_feasible hl
        (hstate.symm ▸ (mem_filter.mp hY).2)
      rw [← hc]
      calc
        I.optimum ≤ (I.cost l.toFinset : WithTop ℕ) :=
          min_le (mem_image_of_mem _ ((I.mem_solutions _).mpr hf))
        _ ≤ (c : WithTop ℕ) := WithTop.coe_le_coe.mpr (hbound.trans hcost.le)

example : demo.closureDP = (4 : WithTop ℕ) := by decide

end LeanLab.DirectedSteiner
