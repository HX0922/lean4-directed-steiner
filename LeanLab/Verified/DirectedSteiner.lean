module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Logic.Relation

/-!
# Directed Steiner connectivity with conjunctive tails

Each purchased hyperarc can fire once all its inputs are available. Outputs persist
and may serve any number of terminals. The inductive semantics also works on an
infinite vertex type, since the instance explicitly lists its finite data.
-/

@[expose] public section

namespace LeanLab

/-- Distinct identifiers allow parallel hyperarcs. Only `edges` may be purchased. -/
structure DirectedSteiner (V E : Type*) where
  edges : Finset E
  /-- An empty input set makes the edge immediately enabled. -/
  tail : E → Finset V
  head : E → Finset V
  weight : E → ℕ
  sources : Finset V
  targets : Finset V

namespace DirectedSteiner

variable {V E : Type*} (I : DirectedSteiner V E) (F : Finset E)

/-- Least forward closure. A cycle with no available input cannot start itself. -/
inductive Reach : V → Prop
  | source {v} (hv : v ∈ I.sources) : Reach v
  | fire {e v} (he : e ∈ F) (ready : ∀ u ∈ I.tail e, Reach u)
      (hv : v ∈ I.head e) : Reach v

def Connects : Prop := ∀ t ∈ I.targets, I.Reach F t

def Feasible : Prop := F ⊆ I.edges ∧ I.Connects F

/-- Charge a shared hyperarc once, independently of the number of derivations. -/
def cost : ℕ := ∑ e ∈ F, I.weight e

def Optimal : Prop := I.Feasible F ∧ ∀ G, I.Feasible G → I.cost F ≤ I.cost G

/-- Every source side omitting a terminal must enable an arc with an output outside. -/
def CoversCuts : Prop :=
  ∀ X : Set V, ↑I.sources ⊆ X → ¬ ↑I.targets ⊆ X →
    ∃ e ∈ F, ↑(I.tail e) ⊆ X ∧ ¬ ↑(I.head e) ⊆ X

/-- The ordinary digraph projection of the purchased hyperarcs. -/
def Adj (u v : V) : Prop := ∃ e ∈ F, u ∈ I.tail e ∧ v ∈ I.head e

/-- With a single input per arc, the projection preserves reachability.
Several projected arcs may still share one cost. -/
theorem reach_iff_path_of_singleton_tail (v : V)
    (single : ∀ e ∈ F, ∃ u, I.tail e = {u}) :
    I.Reach F v ↔ ∃ s ∈ I.sources, Relation.ReflTransGen (I.Adj F) s v := by
  constructor
  · intro h
    induction h with
    | source hs => exact ⟨_, hs, .refl⟩
    | @fire e v he _ hv ih =>
      obtain ⟨u, hu⟩ := single e he
      have hit : u ∈ I.tail e := by simp [hu]
      obtain ⟨s, hs, path⟩ := ih u hit
      exact ⟨s, hs, path.tail ⟨e, he, hit, hv⟩⟩
  · rintro ⟨s, hs, path⟩
    induction path with
    | refl => exact .source hs
    | tail _ edge ih =>
      obtain ⟨e, he, hu, hv⟩ := edge
      obtain ⟨u, heq⟩ := single e he
      rw [heq, Finset.mem_singleton] at hu
      apply Reach.fire he _ hv
      simpa [heq, hu] using ih

/-- Induction into any set closed under the selected hyperarcs. -/
theorem Reach.mem_of_closed {I : DirectedSteiner V E} {F : Finset E} {v : V} {X : Set V}
    (h : I.Reach F v) (hs : ↑I.sources ⊆ X)
    (hc : ∀ e ∈ F, ↑(I.tail e) ⊆ X → ↑(I.head e) ⊆ X) : v ∈ X := by
  induction h with
  | source hv => exact hs hv
  | fire he _ hv ih => exact hc _ he (fun _ hu => ih _ hu) hv

theorem connects_iff_coversCuts : I.Connects F ↔ I.CoversCuts F := by
  constructor
  · intro h X hs ht
    by_contra hcut
    apply ht
    intro t hmem
    apply (h t hmem).mem_of_closed hs
    intro e he hin
    by_contra hout
    exact hcut ⟨e, he, hin, hout⟩
  · intro h t ht
    by_contra hmiss
    obtain ⟨e, he, hin, hout⟩ := h {v | I.Reach F v} (fun _ => Reach.source)
      (fun hsub => hmiss (hsub ht))
    exact hout (fun _ hv => .fire he (fun _ hu => hin hu) hv)

variable {I F} {G : Finset E} {v : V}

theorem Reach.mono (h : I.Reach F v) (hsub : F ⊆ G) : I.Reach G v := by
  induction h with
  | source hv => exact .source hv
  | fire he _ hv ih => exact .fire (hsub he) ih hv

open Finset

variable [DecidableEq V]

/-- Vertices available after all arcs of `G` have fired. -/
def available (I : DirectedSteiner V E) (G : Finset E) : Finset V :=
  I.sources ∪ G.biUnion I.head

theorem available_mono (h : F ⊆ G) : I.available F ⊆ I.available G :=
  union_subset_union_right (biUnion_subset_biUnion_of_subset_left I.head h)

variable [DecidableEq E]

/-- An ordering certificate, built by appending one previously unused, enabled arc. -/
inductive Rooted (I : DirectedSteiner V E) : Finset E → Prop
  | empty : Rooted I ∅
  | add {G : Finset E} {e : E} (prev : Rooted I G) (fresh : e ∉ G)
      (ready : I.tail e ⊆ I.available G) : Rooted I (insert e G)

theorem Rooted.reach (h : I.Rooted G) : ∀ v ∈ I.available G, I.Reach G v := by
  induction h with
  | empty =>
    simpa [available] using (fun v (hv : v ∈ I.sources) => Reach.source (I := I) (F := ∅) hv)
  | @add G e _ _ ready ih =>
    intro v hv
    rw [available, biUnion_insert, ← union_assoc, union_right_comm] at hv
    rcases mem_union.mp hv with hold | hnew
    · exact (ih _ hold).mono (subset_insert _ _)
    · exact .fire (mem_insert_self e G)
        (fun u hu => (ih u (ready hu)).mono (subset_insert _ _)) hnew

private theorem Rooted.batch (h : I.Rooted G) {B : Finset E}
    (ready : ∀ e ∈ B, I.tail e ⊆ I.available G) : I.Rooted (B ∪ G) := by
  induction B using Finset.induction_on with
  | empty => simpa using h
  | @insert e B _ ih =>
    rw [insert_union]
    have hprev := ih (fun b hb => ready b (mem_insert_of_mem hb))
    by_cases he : e ∈ B ∪ G
    · rwa [insert_eq_of_mem he]
    · exact .add hprev he ((ready e (mem_insert_self _ _)).trans
        (available_mono subset_union_right))

variable (I F)

/-- Forward chaining with fuel. Every nonstationary round adds at least one arc. -/
def scan : ℕ → Finset E → Finset E
  | 0, G => G
  | n + 1, G =>
    let K := F.filter (fun e => I.tail e ⊆ I.available G) ∪ G
    if K = G then G else scan n K

private theorem scan_spec (n : ℕ) (hG : I.Rooted G) (hsub : G ⊆ F)
    (bound : F.card ≤ G.card + n) :
    let K := I.scan F n G
    K ⊆ F ∧ I.Rooted K ∧ ∀ e ∈ F, I.tail e ⊆ I.available K → e ∈ K := by
  induction n generalizing G with
  | zero =>
    have heq := eq_of_subset_of_card_le hsub bound
    exact ⟨hsub, hG, fun e he _ => heq.symm ▸ he⟩
  | succ n ih =>
    rw [scan]
    let B := F.filter (fun e => I.tail e ⊆ I.available G)
    by_cases stable : B ∪ G = G
    · rw [ite_eq_left stable]
      have hB : B ⊆ G := (union_subset_iff.mp stable.le).1
      exact ⟨hsub, hG, fun _ he hr => hB (mem_filter.mpr ⟨he, hr⟩)⟩
    · rw [ite_eq_right stable]
      have grows : G.card < (B ∪ G).card :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_right, Ne.symm stable⟩)
      have fuel : F.card ≤ (B ∪ G).card + n := by omega
      exact ih (hG.batch (B := B) fun _ he => (mem_filter.mp he).2)
        (union_subset (filter_subset _ _) hsub) fuel

/-- Remove the selected hyperarcs that can never fire. -/
def active : Finset E := I.scan F F.card ∅

def closure : Finset V := I.available (I.active F)

theorem active_spec :
    I.active F ⊆ F ∧ I.Rooted (I.active F) ∧
    ∀ e ∈ F, I.tail e ⊆ I.closure F → e ∈ I.active F :=
  I.scan_spec F F.card .empty (empty_subset _) (by simp)

@[simp] theorem mem_closure : v ∈ I.closure F ↔ I.Reach F v := by
  obtain ⟨hsub, hroot, hclosed⟩ := I.active_spec F
  constructor
  · exact fun hv => (hroot.reach v hv).mono hsub
  · intro hv
    apply hv.mem_of_closed (X := ↑(I.closure F)) (fun _ hs => mem_union_left _ hs)
    intro e he hin u hu
    exact mem_union_right _ (mem_biUnion.mpr ⟨e, hclosed e he hin, hu⟩)

theorem connects_iff_subset_closure : I.Connects F ↔ I.targets ⊆ I.closure F :=
  ⟨fun h t ht => (I.mem_closure F).mpr (h t ht),
   fun h _ ht => (I.mem_closure F).mp (h ht)⟩

/-! ## Exact reference solver for small instances -/

def solutions : Finset (Finset E) :=
  I.edges.powerset.filter (fun G => I.targets ⊆ I.closure G)

@[simp] theorem mem_solutions : F ∈ I.solutions ↔ I.Feasible F := by
  rw [solutions, mem_filter, mem_powerset, Feasible, connects_iff_subset_closure]

/-- Exhaustive search. The empty family of feasible selections has value `⊤`. -/
def optimum : WithTop ℕ := (I.solutions.image I.cost).min

theorem optimum_eq_top_iff : I.optimum = ⊤ ↔ ¬ I.Connects I.edges := by
  rw [optimum, Finset.min_eq_top, image_eq_empty, ← not_nonempty_iff_eq_empty]
  apply not_congr
  constructor
  · rintro ⟨G, hG⟩
    obtain ⟨hsub, hconn⟩ := (I.mem_solutions G).mp hG
    exact fun t ht => (hconn t ht).mono hsub
  · exact fun h => ⟨I.edges, (I.mem_solutions _).mpr ⟨Subset.rfl, h⟩⟩

theorem optimum_eq_iff (n : ℕ) :
    I.optimum = ↑n ↔ ∃ G, I.Optimal G ∧ I.cost G = n := by
  constructor
  · intro h
    obtain ⟨G, hG, rfl⟩ := mem_image.mp (mem_of_min h)
    refine ⟨G, ⟨(I.mem_solutions G).mp hG, ?_⟩, rfl⟩
    exact fun K hK => min_le_of_eq (mem_image_of_mem _ ((I.mem_solutions K).mpr hK)) h
  · rintro ⟨G, ⟨hG, hmin⟩, rfl⟩
    refine le_antisymm (min_le (mem_image_of_mem _ ((I.mem_solutions G).mpr hG))) ?_
    apply Finset.le_min
    intro m hm
    obtain ⟨K, hK, rfl⟩ := mem_image.mp hm
    exact WithTop.coe_le_coe.mpr (hmin K ((I.mem_solutions K).mp hK))

/-- Check a specific certificate by computation on a small instance. -/
theorem optimal_iff : I.Optimal F ↔ F ∈ I.solutions ∧ I.optimum = ↑(I.cost F) := by
  rw [mem_solutions, optimum_eq_iff]
  constructor
  · exact fun h => ⟨h.1, F, h, rfl⟩
  · rintro ⟨hf, G, hg, heq⟩
    exact ⟨hf, fun K hK => heq ▸ hg.2 K hK⟩

/-! ## The rooted formulation of Directed Steiner Hypertree (DSH) -/

/-- Every chosen edge must be schedulable and every target must be an output.
See Julien-Laferrière et al. (2016), Definition 3 and the DSH problem, doi 10.1038/srep29182. -/
def DSH : Prop := F ⊆ I.edges ∧ I.Rooted F ∧ I.targets ⊆ F.biUnion I.head

theorem DSH.feasible {I : DirectedSteiner V E} {F : Finset E} (h : I.DSH F) :
    I.Feasible F :=
  ⟨h.1, fun t ht => h.2.1.reach t (mem_union_right _ (h.2.2 ht))⟩

theorem prune (hd : Disjoint I.sources I.targets) (h : I.Feasible F) :
    I.DSH (I.active F) ∧ I.cost (I.active F) ≤ I.cost F := by
  obtain ⟨hsub, hroot, _⟩ := I.active_spec F
  refine ⟨⟨hsub.trans h.1, hroot, ?_⟩, sum_le_sum_of_subset hsub⟩
  intro t ht
  have hv := (I.connects_iff_subset_closure F).mp h.2 ht
  exact (mem_union.mp hv).resolve_left (disjoint_left.mp hd.symm ht)

/-- With disjoint sources and targets, requiring a rooted order preserves the optimum. -/
theorem optimum_eq_iff_dsh (hd : Disjoint I.sources I.targets) (n : ℕ) :
    I.optimum = ↑n ↔
    ∃ G, I.DSH G ∧ I.cost G = n ∧ ∀ K, I.DSH K → n ≤ I.cost K := by
  rw [optimum_eq_iff]
  constructor
  · rintro ⟨G, ⟨hG, hmin⟩, rfl⟩
    obtain ⟨hr, hc⟩ := I.prune G hd hG
    exact ⟨_, hr, le_antisymm hc (hmin _ hr.feasible), fun K hK => hmin K hK.feasible⟩
  · rintro ⟨G, hG, rfl, hmin⟩
    refine ⟨G, ⟨hG.feasible, ?_⟩, rfl⟩
    intro K hK
    obtain ⟨hr, hc⟩ := I.prune K hd hK
    exact (hmin _ hr).trans hc

/-! ## A shared output, a conjunctive tail and a cheaper partial alternative -/

/-- From 0, buy both 1 and 2 for 3 units, or just 1 for 1 unit.
Producing 3 costs 1 more and requires both 1 and 2. The terminals are 1 and 3. -/
def demo : DirectedSteiner ℕ ℕ where
  edges := {0, 1, 2}
  tail e := if e = 1 then {1, 2} else {0}
  head e := match e with
    | 0 => {1, 2}
    | 1 => {3}
    | _ => {1}
  weight e := if e = 0 then 3 else 1
  sources := {0}
  targets := {1, 3}

-- The projected path 0 → 1 → 3 ignores the missing second input 2.
example : Relation.ReflTransGen (demo.Adj {1, 2}) 0 3 ∧ ¬ demo.Reach {1, 2} 3 := by
  have p : Relation.ReflTransGen (demo.Adj {1, 2}) 0 1 :=
    .single ⟨2, by decide, by decide, by decide⟩
  refine ⟨p.tail ⟨1, by decide, by decide, by decide⟩, ?_⟩
  rw [← mem_closure]
  decide

example : demo.Optimal {0, 1} ∧ demo.cost {0, 1} = 4 := by
  rw [optimal_iff]
  decide

example : ({ demo with edges := {1, 2} }).optimum = ⊤ := by decide

end DirectedSteiner
end LeanLab
