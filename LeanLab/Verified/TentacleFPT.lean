module

public import LeanLab.Verified.HypergraphReductions
public import LeanLab.Verified.ChainPotential
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Multi-tail / tentacle decomposition for Directed Steiner Hypertree (Q2)

Following Julien-Laferrière et al. (2016), parameterize a directed hypergraph by its
multi-tail hyperarcs `M := {e ∈ E | |tail e| ≥ 2}` and tentacle count
`τ := ∑ e ∈ M, |tail e|`.

1. On edges of tail size at most one, `hubReduction` preserves the optimum and
   yields singleton heads. Empty tails remain immediately enabled. For one
   reachable target the computable `chainLowerBound` equals the optimum.
2. A schedule lists distinct multi-tail edges `seq = [e₁, …, e_r]`, with source
   groups `R₀ = S` and `R_i = head e_i`. Inputs of edge i are assigned to groups
   `j < i` and targets to groups `j ≤ r`. Independent local solutions may overlap.
   Their union costs at most the sum. Conversely, following a rooted selection
   assigns each single-tail purchase to just one group. Together these give

   `OPT(I) = min_{schedule} (∑_{e ∈ seq} w(e) + ∑_{j=0}^r OPT_{≤1}(R_j, D_j))`,

   with `∑_j |D_j| ≤ |T| + τ` and `2 · |M| ≤ τ`.

This module proves the decomposition and parameter bounds. Schedule enumeration,
a multi-target digraph solver and their runtime analysis are outside its scope.
-/

@[expose] public section

namespace LeanLab.DirectedSteiner

open Finset

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- Hyperarcs with conjunctive tails (`|tail e| ≥ 2`). -/
def multiTailEdges (I : DirectedSteiner V E) : Finset E :=
  I.edges.filter fun e => 2 ≤ (I.tail e).card

/-- Hyperarcs with at most one input (`|tail e| ≤ 1`). -/
def singleTailEdges (I : DirectedSteiner V E) : Finset E :=
  I.edges.filter fun e => (I.tail e).card ≤ 1

/-- Total tentacle count `τ = ∑_{e ∈ M} |tail e|` of all multi-tail hyperarcs. -/
def tentacleCount (I : DirectedSteiner V E) : ℕ :=
  ∑ e ∈ I.multiTailEdges, (I.tail e).card

/-- Single-tail restriction of `I` with custom source and target sets. -/
def singleTailSub (I : DirectedSteiner V E) (S' T' : Finset V) : DirectedSteiner V E :=
  { I with edges := I.singleTailEdges, sources := S', targets := T' }

omit [DecidableEq V] [DecidableEq E] in
theorem two_mul_multiTail_card_le_tentacles (I : DirectedSteiner V E) :
    2 * I.multiTailEdges.card ≤ I.tentacleCount := by
  have h : ∑ _e ∈ I.multiTailEdges, 2 ≤ I.tentacleCount :=
    sum_le_sum fun _ he => (mem_filter.mp he).2
  simpa [Nat.mul_comm] using h

/-- Each single-tail subproblem has a cost-equivalent hub reduction with
`|tail| ≤ 1` and `|head| = 1`. An empty tail is still permitted. -/
theorem singleTailSub_hub_digraph (I : DirectedSteiner V E) (S' T' : Finset V) :
    (I.singleTailSub S' T').hubReduction.optimum = (I.singleTailSub S' T').optimum ∧
    (∀ e' ∈ (I.singleTailSub S' T').hubReduction.edges,
      ((I.singleTailSub S' T').hubReduction.tail e').card ≤ 1 ∧
      ((I.singleTailSub S' T').hubReduction.head e').card = 1) := by
  let D := I.singleTailSub S' T'
  exact ⟨D.hubReduction_optimum_eq, fun _ he =>
    ⟨D.hubReduction_tail_card_le_one (fun _ ha => (mem_filter.mp ha).2) he,
      D.hubReduction_head_card he⟩⟩

omit [DecidableEq V] in
private theorem cost_insert_upper (I : DirectedSteiner V E) (e : E) (F : Finset E) :
    I.cost (insert e F) ≤ I.weight e + I.cost F := by
  by_cases he : e ∈ F
  · rw [insert_eq_of_mem he]
    exact Nat.le_add_left _ _
  · exact (sum_insert he).le

/-- Backtrack one relaxation round at a time. Below the initial cap the
minimum is witnessed by a source or an actual derivation, even at price zero. -/
private theorem singleTail_backtrack (I : DirectedSteiner V E)
    (hsingle : I.multiTailEdges = ∅) (k : ℕ) (v : V)
    (hlt : I.chainIter k v < I.cost I.edges) :
    ∃ F ⊆ I.edges, I.Reach F v ∧ I.cost F ≤ I.chainIter k v := by
  induction k generalizing v with
  | zero =>
    by_cases hs : v ∈ I.sources
    · exact ⟨∅, empty_subset _, .source hs, by simp [cost]⟩
    · simp [chainIter, chainInit, hs] at hlt
  | succ k ih =>
    have hm : I.chainIter (k + 1) v ∈ insert (I.chainIter k v)
        ((I.edges.filter fun e => v ∈ I.head e).image fun e =>
          I.weight e + (I.tail e).sup (I.chainIter k)) := by
      rw [chainIter, chainStep]
      exact min'_mem _ _
    rcases mem_insert.mp hm with heq | h
    · rw [heq] at hlt ⊢
      exact ih v hlt
    obtain ⟨e, he, heq⟩ := mem_image.mp h
    obtain ⟨he, hv⟩ := mem_filter.mp he
    have hone : (I.tail e).card ≤ 1 := by
      by_contra! hn
      have hm : e ∈ I.multiTailEdges := mem_filter.mpr ⟨he, hn⟩
      simp [hsingle] at hm
    rw [← heq] at hlt ⊢
    rcases (I.tail e).eq_empty_or_nonempty with hem | ⟨u, hu⟩
    · exact ⟨{e}, singleton_subset_iff.mpr he,
        .fire (mem_singleton_self _) (by simp [hem]) hv, by simp [cost]⟩
    · have hle : I.chainIter k u ≤ (I.tail e).sup (I.chainIter k) := le_sup hu
      obtain ⟨F, hf, hr, hw⟩ := ih u (by omega)
      refine ⟨insert e F, insert_subset_iff.mpr ⟨he, hf⟩,
        .fire (mem_insert_self _ _) ?_ hv,
        (I.cost_insert_upper e F).trans (Nat.add_le_add_left (hw.trans hle) _)⟩
      intro a ha
      have : a = u := Finset.card_le_one_iff.mp hone ha hu
      exact this.symm ▸ hr.mono (subset_insert _ _)

/-- Single-tail, single-target base case: when there are no multi-tail arcs and a single
reachable target `{t}`, `chainLowerBound` matches `optimum` exactly. -/
theorem singleTail_singleton_target_optimum (I : DirectedSteiner V E) (t : V)
    (hsingle : I.multiTailEdges = ∅) (ht : I.targets = {t}) (hconn : I.Connects I.edges) :
    I.optimum = (I.chainLowerBound : WithTop ℕ) := by
  have hbound : I.chainLowerBound = I.chainPotential t := by
    simp [chainLowerBound, ht]
  have hex : ∃ F, I.Feasible F ∧ I.cost F ≤ I.chainLowerBound := by
    by_cases hlt : I.chainLowerBound < I.cost I.edges
    · rw [hbound] at hlt ⊢
      obtain ⟨F, hf, hr, hw⟩ := I.singleTail_backtrack hsingle _ t hlt
      exact ⟨F, ⟨hf, by simpa [Connects, ht] using hr⟩, hw⟩
    exact ⟨I.edges, ⟨Subset.rfl, hconn⟩, le_of_not_gt hlt⟩
  obtain ⟨F, hf, hw⟩ := hex
  exact (I.optimum_eq_iff _).mpr ⟨F, ⟨hf, fun _ hg => hw.trans (I.chainLowerBound_le_cost hg)⟩,
    le_antisymm hw (I.chainLowerBound_le_cost hf)⟩

/-! ## Exact multi-tail firing schedule and demand partition -/

/-- A firing schedule of distinct multi-tail hyperarcs `seq` together with an assignment of
each multi-tail input to a strictly earlier source group and each target to a source group. -/
structure MultiTailSchedule (I : DirectedSteiner V E) where
  seq : List E
  nodup : seq.Nodup
  mem_multi : ∀ e ∈ seq, e ∈ I.multiTailEdges
  assignTail : (i : Fin seq.length) → V → Fin (i.val + 1)
  assignTarget : V → Fin (seq.length + 1)

namespace MultiTailSchedule

variable {I : DirectedSteiner V E}

/-- Source group `0` is `I.sources`; group `i + 1` is `I.head (seq[i])`. -/
def groupSources (S : MultiTailSchedule I) (j : Fin (S.seq.length + 1)) : Finset V :=
  match j with
  | ⟨0, _⟩ => I.sources
  | ⟨i + 1, hi⟩ => I.head (S.seq[i]'(Nat.lt_of_succ_lt_succ hi))

/-- Demand assigned to source group `j`: targets assigned to `j` plus inputs of strictly
later scheduled multi-tail edges assigned to `j`. -/
def groupDemand (S : MultiTailSchedule I) (j : Fin (S.seq.length + 1)) : Finset V :=
  (I.targets.filter fun t => S.assignTarget t = j) ∪
    (Finset.univ : Finset (Fin S.seq.length)).biUnion fun i =>
      if j.val ≤ i.val then
        (I.tail (S.seq[i])).filter fun u => (S.assignTail i u).val = j.val
      else
        ∅

private def tailGroup (S : MultiTailSchedule I) (i : Fin S.seq.length) (u : V) :
    Fin (S.seq.length + 1) :=
  ⟨(S.assignTail i u).val, by have := (S.assignTail i u).isLt; omega⟩

omit [DecidableEq E] in
private theorem groupDemand_eq (S : MultiTailSchedule I) (j : Fin (S.seq.length + 1)) :
    S.groupDemand j = (I.targets.filter fun t => S.assignTarget t = j) ∪
      univ.biUnion fun i : Fin S.seq.length =>
        (I.tail S.seq[i]).filter fun u => S.tailGroup i u = j := by
  unfold groupDemand
  congr 1
  apply biUnion_congr rfl
  intro i _
  ext u
  by_cases h : j.val ≤ i.val
  · simp [h, tailGroup, Fin.ext_iff]
  · have hn : (S.assignTail i u).val ≠ j.val := by have := (S.assignTail i u).isLt; omega
    simp [h, tailGroup, Fin.ext_iff, hn]

omit [DecidableEq V] in
private theorem sum_fiber_card {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Finset V) (f : V → κ) : ∑ j, (A.filter fun u => f u = j).card = A.card := by
  simpa using sum_fiberwise A f (fun _ => (1 : ℕ))

/-- Total number of assigned demands across all source groups is bounded by `|T| + τ`. -/
theorem sum_groupDemand_card_le (S : MultiTailSchedule I) :
    ∑ j : Fin (S.seq.length + 1), (S.groupDemand j).card ≤
      I.targets.card + I.tentacleCount := by
  calc
    _ ≤ ∑ j : Fin (S.seq.length + 1),
          ((I.targets.filter fun t => S.assignTarget t = j).card +
            ∑ i : Fin S.seq.length, ((I.tail S.seq[i]).filter fun u =>
              S.tailGroup i u = j).card) := by
      apply sum_le_sum
      intro j _
      rw [S.groupDemand_eq]
      exact (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
    _ = I.targets.card + ∑ i : Fin S.seq.length, (I.tail S.seq[i]).card := by
      rw [sum_add_distrib, sum_fiber_card, sum_comm]
      exact congrArg (I.targets.card + ·) (sum_congr rfl fun i _ =>
        sum_fiber_card _ (S.tailGroup i))
    _ ≤ _ := by
      apply Nat.add_le_add_left
      let A := univ.image S.seq.get
      have ha : A ⊆ I.multiTailEdges := by
        intro e he
        obtain ⟨i, _, rfl⟩ := mem_image.mp he
        exact S.mem_multi _ (List.get_mem _ i)
      apply le_trans _ (sum_le_sum_of_subset (f := fun e => (I.tail e).card) ha)
      exact (sum_image (f := fun e => (I.tail e).card) S.nodup.injective_get.injOn).symm.le

/-- Total cost of schedule `S`: sum of scheduled multi-tail weights plus the sum of exact
single-tail subproblem optima across all source groups `0..r`. -/
def evalCost (S : MultiTailSchedule I) : WithTop ℕ :=
  ((S.seq.map I.weight).sum : WithTop ℕ) +
    ∑ j : Fin (S.seq.length + 1), (I.singleTailSub (S.groupSources j) (S.groupDemand j)).optimum

omit [DecidableEq V] in
private theorem cost_union_le (I : DirectedSteiner V E) (A B : Finset E) :
    I.cost (A ∪ B) ≤ I.cost A + I.cost B :=
  (Nat.le_add_right _ (I.cost (A ∩ B))).trans_eq sum_union_inter

omit [DecidableEq V] in
private theorem cost_biUnion_le {J : Type*} (I : DirectedSteiner V E)
    (js : Finset J) (G : J → Finset E) :
    I.cost (js.biUnion G) ≤ ∑ j ∈ js, I.cost (G j) := by
  classical
  induction js using Finset.induction_on with
  | empty => simp [cost]
  | insert j js hj ih =>
    rw [biUnion_insert, sum_insert hj]
    exact (cost_union_le _ _ _).trans (Nat.add_le_add_left ih _)

/-- Joining the local solutions is safe in schedule order. Each input
of edge i can only be assigned to one of groups 0 through i. -/
private theorem join_feasible (S : MultiTailSchedule I)
    (G : Fin (S.seq.length + 1) → Finset E)
    (hf : ∀ j, (I.singleTailSub (S.groupSources j) (S.groupDemand j)).Feasible (G j)) :
    I.Feasible (S.seq.toFinset ∪ univ.biUnion G) := by
  let K := S.seq.toFinset ∪ univ.biUnion G
  have serve (j : Fin (S.seq.length + 1)) (hr : ∀ v ∈ S.groupSources j, I.Reach K v) :
      ∀ v ∈ S.groupDemand j, I.Reach K v := by
    intro v hv
    have h := (hf j).2 v hv
    clear hv
    induction h with
    | source hs => exact hr _ hs
    | fire he _ hv ih =>
      exact .fire (mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ _, he⟩)) ih hv
  have ready (n : ℕ) (hn : n < S.seq.length + 1) :
      ∀ v ∈ S.groupSources ⟨n, hn⟩, I.Reach K v := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => exact fun _ hs => .source hs
      | succ n =>
        let i : Fin S.seq.length := ⟨n, Nat.lt_of_succ_lt_succ hn⟩
        intro v hv
        refine .fire (e := S.seq[i])
          (mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem i.isLt))) ?_ hv
        intro u hu
        have hj : (S.tailGroup i u).val < n + 1 := (S.assignTail i u).isLt
        apply serve (S.tailGroup i u) (ih _ hj (S.tailGroup i u).isLt) u
        rw [S.groupDemand_eq]
        exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hu, rfl⟩⟩)
  constructor
  · intro e he
    rcases mem_union.mp he with hm | hs
    · exact (mem_filter.mp (S.mem_multi e (List.mem_toFinset.mp hm))).1
    · obtain ⟨j, _, hj⟩ := mem_biUnion.mp hs
      exact (mem_filter.mp ((hf j).1 hj)).1
  · intro t ht
    apply serve (S.assignTarget t) (ready _ (S.assignTarget t).isLt) t
    exact mem_union_left _ (mem_filter.mpr ⟨ht, rfl⟩)

/-- Soundness: every multi-tail schedule upper-bounds `I.optimum`. -/
theorem optimum_le (S : MultiTailSchedule I) : I.optimum ≤ S.evalCost := by
  let D := fun j => I.singleTailSub (S.groupSources j) (S.groupDemand j)
  by_cases h : ∃ j, (D j).optimum = ⊤
  · have htop : ∑ j, (D j).optimum = ⊤ := WithTop.sum_eq_top.mpr
      (by obtain ⟨j, hj⟩ := h; exact ⟨j, mem_univ _, hj⟩)
    unfold evalCost
    rw [htop, WithTop.add_top]
    exact le_top
  push Not at h
  have hex (j) : ∃ G, (D j).Feasible G ∧ (D j).optimum = ↑(I.cost G) := by
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (h j)
    obtain ⟨G, ho, _⟩ := ((D j).optimum_eq_iff n).mp hn.symm
    exact ⟨G, ho.1, (((D j).optimal_iff G).mp ho).2⟩
  choose G hf hw using hex
  have hsol := (I.mem_solutions _).mpr (S.join_feasible G hf)
  apply le_trans (min_le (mem_image_of_mem I.cost hsol))
  have hsum : ∑ j, (D j).optimum = ↑(∑ j, I.cost (G j)) := by
    exact (sum_congr rfl (fun j _ => hw j)).trans (WithTop.coe_sum _ _).symm
  unfold evalCost
  rw [hsum]
  apply le_trans _ (WithTop.coe_add (S.seq.map I.weight).sum (∑ j, I.cost (G j))).le
  apply WithTop.coe_le_coe.mpr
  apply (cost_union_le I _ _).trans
  exact Nat.add_le_add (List.sum_toFinset I.weight S.nodup).le
    (cost_biUnion_le _ _ _)

end MultiTailSchedule

/-! ## Recording a schedule while following a rooted selection -/

-- Nat indices let earlier groups keep their names when a new group is appended.
private def released (I : DirectedSteiner V E) (l : List E) : ℕ → Finset V
  | 0 => I.sources
  | i + 1 => if h : i < l.length then I.head l[i] else ∅

omit [DecidableEq V] [DecidableEq E] in
private theorem released_append (I : DirectedSteiner V E) (l : List E) (e : E)
    {j : ℕ} (hj : j ≤ l.length) : released I (l ++ [e]) j = released I l j := by
  cases j with
  | zero => rfl
  | succ i =>
    have h : i < l.length := hj
    have ha : i < (l ++ [e]).length := by simp; omega
    simp only [released, dite_eq_left ha, dite_eq_left h, List.getElem_append_left h]

omit [DecidableEq V] [DecidableEq E] in
private theorem released_last (I : DirectedSteiner V E) (l : List E) (e : E) :
    released I (l ++ [e]) (l.length + 1) = I.head e := by
  have h : l.length < (l ++ [e]).length := by simp
  rw [released, dite_eq_left h, List.getElem_concat_length rfl]

omit [DecidableEq V] [DecidableEq E] in
private theorem MultiTailSchedule.groupSources_eq {I : DirectedSteiner V E}
    (S : MultiTailSchedule I) (j : Fin (S.seq.length + 1)) :
    S.groupSources j = released I S.seq j.val := by
  obtain ⟨_ | i, hi⟩ := j
  · rfl
  · simp [groupSources, released, Nat.lt_of_succ_lt_succ hi]

-- A derivation in a group is independent of its eventual demand set.
private def Served (I : DirectedSteiner V E) (l : List E) (P : ℕ → Finset E)
    (n : ℕ) (v : V) : Prop :=
  ∃ j ≤ n, ∀ D, (I.singleTailSub (released I l j) D).Reach (P j) v

omit [DecidableEq V] [DecidableEq E] in
private theorem Served.enlarge {I : DirectedSteiner V E} {l : List E}
    {P Q : ℕ → Finset E} {n : ℕ} {v : V}
    (h : Served I l P n v) (hsub : ∀ j, P j ⊆ Q j) : Served I l Q n v := by
  obtain ⟨j, hj, hr⟩ := h
  exact ⟨j, hj, fun D => (hr D).mono (hsub j)⟩

omit [DecidableEq V] [DecidableEq E] in
private theorem Served.append {I : DirectedSteiner V E} {l : List E}
    {P : ℕ → Finset E} {n : ℕ} {v : V}
    (h : Served I l P n v) (hn : n ≤ l.length) (e : E) :
    Served I (l ++ [e]) P n v := by
  obtain ⟨j, hj, hr⟩ := h
  refine ⟨j, hj, ?_⟩
  rw [released_append I l e (hj.trans hn)]
  exact hr

/-- A prefix accounts for all multi-tail edges and a family of local purchases.
The cost bound holds for every finite set of group indices. Each new single-tail
edge goes to just one group, even when several can already supply its input. -/
private structure Routing (I : DirectedSteiner V E) (G : Finset E) where
  seq : List E
  part : ℕ → Finset E
  nodup : seq.Nodup
  purchased : ∀ e ∈ seq, e ∈ G
  multi : ∀ e ∈ seq, e ∈ I.multiTailEdges
  small : ∀ j, part j ⊆ I.singleTailEdges
  bill : ∀ J : Finset ℕ, (seq.map I.weight).sum + ∑ j ∈ J, I.cost (part j) ≤ I.cost G
  inputs : ∀ i (hi : i < seq.length), ∀ u ∈ I.tail seq[i], Served I seq part i u
  reached : ∀ v ∈ I.available G, Served I seq part seq.length v

namespace Routing

variable {I : DirectedSteiner V E} {G : Finset E}

private def start (I : DirectedSteiner V E) : Routing I ∅ where
  seq := []
  part _ := ∅
  nodup := by simp
  purchased := by simp
  multi := by simp
  small _ := empty_subset _
  bill := by simp [cost]
  inputs := by simp
  reached v hv := ⟨0, le_rfl, fun _ => .source (by simpa [available, singleTailSub, released] using hv)⟩

private theorem add_single (R : Routing I G) {e : E} (he : e ∈ I.singleTailEdges)
    (fresh : e ∉ G) (ready : I.tail e ⊆ I.available G) :
    Nonempty (Routing I (insert e G)) := by
  have hex : ∃ k ≤ R.seq.length, ∀ u ∈ I.tail e, ∀ D,
      (I.singleTailSub (released I R.seq k) D).Reach (R.part k) u := by
    rcases (I.tail e).eq_empty_or_nonempty with hem | ⟨u, hu⟩
    · exact ⟨0, Nat.zero_le _, by simp [hem]⟩
    · obtain ⟨k, hk, hr⟩ := R.reached u (ready hu)
      refine ⟨k, hk, fun v hv => ?_⟩
      have hvu := Finset.card_le_one_iff.mp (mem_filter.mp he).2 hv hu
      exact hvu.symm ▸ hr
  obtain ⟨k, hk, hr⟩ := hex
  let P (j : ℕ) := if k = j then insert e (R.part j) else R.part j
  have grow (j) : R.part j ⊆ P j := by
    by_cases h : k = j
    · simpa only [P, ite_eq_left h] using subset_insert e (R.part j)
    · simp [P, h]
  refine ⟨⟨R.seq, P, R.nodup, fun a ha => mem_insert_of_mem (R.purchased a ha),
    R.multi, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    unfold P
    split
    · exact insert_subset_iff.mpr ⟨he, R.small j⟩
    · exact R.small j
  · intro J
    have hdelta : ∑ j ∈ J, I.cost (P j) ≤ (∑ j ∈ J, I.cost (R.part j)) + I.weight e := by
      calc
        _ ≤ ∑ j ∈ J, ((if k = j then I.weight e else 0) + I.cost (R.part j)) := by
          apply sum_le_sum
          intro j _
          by_cases h : k = j
          · simpa only [P, ite_eq_left h] using I.cost_insert_upper e (R.part j)
          · simp [P, h]
        _ ≤ _ := by
          rw [sum_add_distrib, sum_ite_eq]
          split <;> omega
    have hc : I.cost (insert e G) = I.weight e + I.cost G := sum_insert fresh
    have := R.bill J
    omega
  · exact fun i hi u hu => (R.inputs i hi u hu).enlarge grow
  · intro v hv
    rw [available, biUnion_insert, ← union_assoc, union_right_comm] at hv
    rcases mem_union.mp hv with ho | hn
    · exact (R.reached v ho).enlarge grow
    · refine ⟨k, hk, fun D => .fire (e := e) (by simp [P]) ?_ hn⟩
      exact fun u hu => (hr u hu D).mono (grow k)

private theorem add_multi (R : Routing I G) {e : E} (he : e ∈ I.multiTailEdges)
    (fresh : e ∉ G) (ready : I.tail e ⊆ I.available G) :
    Nonempty (Routing I (insert e G)) := by
  have hn : e ∉ R.seq := fun hm => fresh (R.purchased e hm)
  refine ⟨⟨R.seq ++ [e], R.part, ?_, ?_, ?_, R.small, ?_, ?_, ?_⟩⟩
  · simpa only [List.concat_eq_append] using (List.nodup_concat R.seq e).mpr ⟨hn, R.nodup⟩
  · intro a ha
    rcases List.mem_append.mp ha with hm | hm
    · exact mem_insert_of_mem (R.purchased _ hm)
    · exact mem_insert.mpr (.inl (List.mem_singleton.mp hm))
  · intro a ha
    rcases List.mem_append.mp ha with hm | hm
    · exact R.multi _ hm
    · exact (List.mem_singleton.mp hm).symm ▸ he
  · intro J
    have hc : I.cost (insert e G) = I.weight e + I.cost G := sum_insert fresh
    have := R.bill J
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    omega
  · intro i hi u hu
    by_cases hi' : i < R.seq.length
    · rw [List.getElem_append_left hi'] at hu
      exact (R.inputs i hi' u hu).append hi'.le e
    · have hi' : i = R.seq.length := by simp at hi; omega
      rw [List.getElem_concat_length hi'] at hu
      subst i
      exact (R.reached u (ready hu)).append le_rfl e
  · intro v hv
    rw [available, biUnion_insert, ← union_assoc, union_right_comm] at hv
    rcases mem_union.mp hv with ho | hn
    · obtain ⟨j, hj, hr⟩ := (R.reached v ho).append le_rfl e
      exact ⟨j, by simp; omega, hr⟩
    · refine ⟨R.seq.length + 1, by simp, ?_⟩
      rw [released_last]
      exact fun _ => .source hn

private theorem of_rooted (hr : I.Rooted G) (hG : G ⊆ I.edges) :
    Nonempty (Routing I G) := by
  induction hr with
  | empty => exact ⟨start I⟩
  | @add G e _ fresh ready ih =>
    obtain ⟨he, hsub⟩ := insert_subset_iff.mp hG
    obtain ⟨R⟩ := ih hsub
    by_cases hone : (I.tail e).card ≤ 1
    · exact R.add_single (mem_filter.mpr ⟨he, hone⟩) fresh ready
    exact R.add_multi (mem_filter.mpr ⟨he, by omega⟩) fresh ready

omit [DecidableEq E] in
/-- Only the values on the requested vertices matter. Use group zero
for all other vertices so that the schedule has total assignment functions. -/
private theorem assign (R : Routing I G) {A : Finset V} {n : ℕ}
    (h : ∀ v ∈ A, Served I R.seq R.part n v) :
    ∃ f : V → Fin (n + 1), ∀ v ∈ A, ∀ D,
      (I.singleTailSub (released I R.seq (f v).val) D).Reach (R.part (f v).val) v := by
  have pick (v : V) : ∃ j : Fin (n + 1), v ∈ A → ∀ D,
      (I.singleTailSub (released I R.seq j.val) D).Reach (R.part j.val) v := by
    by_cases hv : v ∈ A
    · obtain ⟨j, hj, hr⟩ := h v hv
      exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, fun _ => hr⟩
    · exact ⟨0, fun ha => (hv ha).elim⟩
  choose f hf using pick
  exact ⟨f, hf⟩

private theorem schedule (R : Routing I G) (ht : I.targets ⊆ I.available G) :
    ∃ S : MultiTailSchedule I, S.evalCost ≤ (I.cost G : WithTop ℕ) := by
  have forTail (i : Fin R.seq.length) := R.assign (R.inputs i i.isLt)
  choose a ha using forTail
  obtain ⟨b, hb⟩ := R.assign (A := I.targets) (fun v hv => R.reached v (ht hv))
  let S : MultiTailSchedule I := ⟨R.seq, R.nodup, R.multi, a, b⟩
  let D := fun j => I.singleTailSub (S.groupSources j) (S.groupDemand j)
  have hf (j : Fin (S.seq.length + 1)) : (D j).Feasible (R.part j.val) := by
    refine ⟨R.small _, ?_⟩
    intro v hv
    change v ∈ S.groupDemand j at hv
    change (I.singleTailSub (S.groupSources j) (S.groupDemand j)).Reach (R.part j.val) v
    rw [S.groupSources_eq]
    rw [S.groupDemand_eq] at hv
    rcases mem_union.mp hv with hm | hm
    · obtain ⟨htarget, rfl⟩ := mem_filter.mp hm
      exact hb v htarget _
    · obtain ⟨i, _, h⟩ := mem_biUnion.mp hm
      obtain ⟨htail, rfl⟩ := mem_filter.mp h
      exact ha i v htail _
  have hsum : ∑ j, (D j).optimum ≤ ↑(∑ j : Fin (S.seq.length + 1), I.cost (R.part j.val)) := by
    apply le_trans _ (WithTop.coe_sum _ _).symm.le
    apply sum_le_sum
    intro j _
    exact min_le (mem_image_of_mem (D j).cost (((D j).mem_solutions _).mpr (hf j)))
  have hc := R.bill (univ.image fun j : Fin (S.seq.length + 1) => j.val)
  rw [sum_image (fun _ _ _ _ h => Fin.ext h)] at hc
  refine ⟨S, ?_⟩
  unfold MultiTailSchedule.evalCost
  apply le_trans (add_le_add_right hsum _)
  exact (WithTop.coe_add (R.seq.map I.weight).sum _).symm.le.trans
    (WithTop.coe_le_coe.mpr hc)

end Routing

/-- Completeness: every feasible selection `F` induces a multi-tail schedule whose exact
decomposed cost (with zero single-tail double-counting) is at most `I.cost F`. -/
theorem exists_schedule_le_cost (I : DirectedSteiner V E) {F : Finset E} (hf : I.Feasible F) :
    ∃ S : MultiTailSchedule I, S.evalCost ≤ (I.cost F : WithTop ℕ) := by
  obtain ⟨hsub, hr, _⟩ := I.active_spec F
  obtain ⟨R⟩ := Routing.of_rooted hr (hsub.trans hf.1)
  obtain ⟨S, hs⟩ := R.schedule ((I.connects_iff_subset_closure F).mp hf.2)
  exact ⟨S, hs.trans (WithTop.coe_le_coe.mpr (sum_le_sum_of_subset hsub))⟩

/-- Exact optimum characterization via multi-tail schedule decomposition. -/
theorem optimum_eq_iff_schedule (I : DirectedSteiner V E) (n : ℕ) :
    I.optimum = (n : ℕ) ↔
      (∃ S : MultiTailSchedule I, S.evalCost = (n : ℕ)) ∧
      (∀ S : MultiTailSchedule I, (n : ℕ) ≤ S.evalCost) := by
  constructor
  · intro h
    obtain ⟨G, hg, hw⟩ := (I.optimum_eq_iff n).mp h
    obtain ⟨S, hs⟩ := I.exists_schedule_le_cost hg.1
    rw [hw] at hs
    exact ⟨⟨S, le_antisymm hs (h.ge.trans S.optimum_le)⟩, fun R => h.ge.trans R.optimum_le⟩
  · rintro ⟨⟨S, hs⟩, hl⟩
    refine le_antisymm (S.optimum_le.trans_eq hs) ?_
    apply Finset.le_min
    intro m hm
    obtain ⟨F, hf, rfl⟩ := mem_image.mp hm
    obtain ⟨R, hr⟩ := I.exists_schedule_le_cost ((I.mem_solutions F).mp hf)
    exact (hl R).trans hr

theorem optimum_eq_top_iff_schedule (I : DirectedSteiner V E) :
    I.optimum = ⊤ ↔ ∀ S : MultiTailSchedule I, S.evalCost = ⊤ := by
  constructor
  · exact fun h S => top_unique (h.ge.trans S.optimum_le)
  · intro h
    apply I.optimum_eq_top_iff.mpr
    intro hc
    obtain ⟨S, hs⟩ := I.exists_schedule_le_cost ⟨Subset.rfl, hc⟩
    exact WithTop.coe_ne_top (top_unique ((h S).ge.trans hs))

end LeanLab.DirectedSteiner
