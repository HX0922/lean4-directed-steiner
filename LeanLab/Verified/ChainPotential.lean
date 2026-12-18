module

public import LeanLab.Verified.DirectedSteiner
import LeanLab.Verified.SteinerSharing

/-!
# Chain potential lower bounds (L1) and multi-target cost splitting (L1b)

Any vertex potential `d : V → ℕ` that vanishes on `I.sources` and increases by at most
`I.weight e` above `(I.tail e).sup d` across each edge `e` bounds `I.cost F` from below
at every reachable vertex. Iterating Bellman-Ford-style min-max relaxation produces a
computable valid potential `chainPotential`, and combining multiple potentials with
shared edge budgets yields the multi-target cost-splitting bound via `sum_bounds`.
-/

@[expose] public section

namespace LeanLab.DirectedSteiner

open Finset

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- Any valid vertex potential bounds the cost of every rooted selection on all available
vertices. Proved directly by induction on `I.Rooted G` (no edge-removal lemma needed). -/
theorem potential_le_cost_of_rooted (I : DirectedSteiner V E) {G : Finset E}
    (hr : I.Rooted G) (d : V → ℕ)
    (hS : ∀ s ∈ I.sources, d s = 0)
    (hE : ∀ e ∈ G, ∀ v ∈ I.head e, d v ≤ I.weight e + (I.tail e).sup d) :
    ∀ v ∈ I.available G, d v ≤ I.cost G := by
  induction hr with
  | empty =>
    intro v hv
    have hs : v ∈ I.sources := by simpa [available] using hv
    simp [hS v hs, cost]
  | @add G e _ fresh ready ih =>
    have hG := ih (fun f hf => hE f (mem_insert_of_mem hf))
    intro v hv
    rw [available, biUnion_insert, ← union_assoc, union_right_comm] at hv
    rw [cost, sum_insert fresh]
    change d v ≤ I.weight e + I.cost G
    rcases mem_union.mp hv with hold | hnew
    · exact (hG v hold).trans (Nat.le_add_left _ _)
    · exact (hE e (mem_insert_self e G) v hnew).trans
        (Nat.add_le_add_left (Finset.sup_le fun u hu => hG u (ready hu)) _)

/-- L1 (potential form): every valid chain potential bounds `I.cost F` at every reachable
vertex, even when `F` contains cycles or inactive hyperarcs. -/
theorem potential_le_cost (I : DirectedSteiner V E) (F : Finset E) (d : V → ℕ)
    (hS : ∀ s ∈ I.sources, d s = 0)
    (hE : ∀ e ∈ F, ∀ v ∈ I.head e, d v ≤ I.weight e + (I.tail e).sup d) :
    ∀ v, I.Reach F v → d v ≤ I.cost F := by
  intro v hv
  obtain ⟨hsub, hroot, _⟩ := I.active_spec F
  exact (I.potential_le_cost_of_rooted hroot d hS (fun e he => hE e (hsub he))
    v ((I.mem_closure F).mpr hv)).trans (sum_le_sum_of_subset hsub)

/-- Initial upper cap for computable chain-potential relaxation (`D_max`). -/
def chainInit (I : DirectedSteiner V E) (v : V) : ℕ :=
  if v ∈ I.sources then 0 else I.cost I.edges

/-- One synchronous relaxation pass updating every vertex by its cheapest incoming hyperarc. -/
def chainStep (I : DirectedSteiner V E) (d : V → ℕ) (v : V) : ℕ :=
  let vals : Finset ℕ :=
    insert (d v) ((I.edges.filter fun e => v ∈ I.head e).image fun e =>
      I.weight e + (I.tail e).sup d)
  vals.min' (insert_nonempty _ _)

/-- Iterate `chainStep` for `k` rounds from `chainInit`. -/
def chainIter (I : DirectedSteiner V E) : ℕ → V → ℕ
  | 0 => I.chainInit
  | k + 1 => I.chainStep (I.chainIter k)

/-- Vertices that can ever drop below the initial cap. -/
def chainSupport (I : DirectedSteiner V E) : Finset V :=
  I.sources ∪ I.edges.biUnion I.head

/-- Computable truncated chain potential `D_max`, running `|chainSupport|` relaxation rounds. -/
def chainPotential (I : DirectedSteiner V E) : V → ℕ :=
  I.chainIter I.chainSupport.card

/-- Computable scalar lower bound `max_{t ∈ T} D_max(t)`. -/
def chainLowerBound (I : DirectedSteiner V E) : ℕ :=
  I.targets.sup I.chainPotential

omit [DecidableEq E] in
theorem chainIter_antitone (I : DirectedSteiner V E) (k : ℕ) (v : V) :
    I.chainIter (k + 1) v ≤ I.chainIter k v := by
  rw [chainIter, chainStep]
  exact min'_le _ _ (mem_insert_self _ _)

omit [DecidableEq E] in
theorem chainIter_sources (I : DirectedSteiner V E) (k : ℕ) {s : V} (hs : s ∈ I.sources) :
    I.chainIter k s = 0 := by
  induction k with
  | zero => simp [chainIter, chainInit, hs]
  | succ k ih =>
    have h := I.chainIter_antitone k s
    omega

omit [DecidableEq E] in
private theorem chainStep_le_edge (I : DirectedSteiner V E) (d : V → ℕ)
    {e : E} (he : e ∈ I.edges) {v : V} (hv : v ∈ I.head e) :
    I.chainStep d v ≤ I.weight e + (I.tail e).sup d := by
  unfold chainStep
  exact min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨he, hv⟩)))

omit [DecidableEq E] in
private theorem exists_edge_of_chainStep_le (I : DirectedSteiner V E) (d : V → ℕ)
    {v : V} {a : ℕ} (hstep : I.chainStep d v ≤ a) (hprev : a < d v) :
    ∃ e ∈ I.edges, v ∈ I.head e ∧ I.weight e + (I.tail e).sup d ≤ a := by
  have hmin : I.chainStep d v ∈ insert (d v) ((I.edges.filter fun e => v ∈ I.head e).image
      fun e => I.weight e + (I.tail e).sup d) := by
    unfold chainStep
    exact min'_mem _ _
  rcases mem_insert.mp hmin with h | h
  · omega
  · obtain ⟨e, he, heq⟩ := mem_image.mp h
    exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2, heq.trans_le hstep⟩

omit [DecidableEq E] in
/-- A threshold first crossed in round `k + 1` requires at least `k + 1` distinct
vertices in the support at or below that threshold. Trace a cheaper incoming edge
back to a tail that crossed a weakly smaller threshold one round earlier. The
current vertex is absent from that earlier threshold set, so its cardinality grows. -/
private theorem card_chainSupport_of_threshold (I : DirectedSteiner V E) (k : ℕ)
    {v : V} {a : ℕ} (hnew : I.chainIter (k + 1) v ≤ a) (hold : a < I.chainIter k v) :
    k + 1 ≤ (I.chainSupport.filter fun u => I.chainIter (k + 1) u ≤ a).card := by
  induction k generalizing v a with
  | zero =>
    obtain ⟨e, he, hv, _⟩ := I.exists_edge_of_chainStep_le (I.chainIter 0) hnew hold
    have hmem : v ∈ I.chainSupport := mem_union_right _ (mem_biUnion.mpr ⟨e, he, hv⟩)
    exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hmem, hnew⟩⟩
  | succ k ih =>
    obtain ⟨e, he, hv, heval⟩ :=
      I.exists_edge_of_chainStep_le (I.chainIter (k + 1)) hnew hold
    let b := (I.tail e).sup (I.chainIter (k + 1))
    change I.weight e + b ≤ a at heval
    have hb : b ≤ a := by omega
    have htail : b < (I.tail e).sup (I.chainIter k) := by
      by_contra! h
      have step : I.chainIter (k + 1) v ≤ I.weight e + (I.tail e).sup (I.chainIter k) :=
        I.chainStep_le_edge _ he hv
      omega
    obtain ⟨u, hu, huold⟩ := Finset.lt_sup_iff.mp htail
    have hunew : I.chainIter (k + 1) u ≤ b := le_sup hu
    have hcount := ih hunew huold
    let A := I.chainSupport.filter fun u => I.chainIter (k + 1) u ≤ b
    let B := I.chainSupport.filter fun u => I.chainIter (k + 1 + 1) u ≤ a
    have hsub : A ⊆ B := by
      intro x hx
      obtain ⟨hxs, hxval⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hxs, ((I.chainIter_antitone (k + 1) x).trans hxval).trans hb⟩
    have hvB : v ∈ B := mem_filter.mpr
      ⟨mem_union_right _ (mem_biUnion.mpr ⟨e, he, hv⟩), hnew⟩
    have hvA : v ∉ A := fun h => (not_lt_of_ge ((mem_filter.mp h).2.trans hb)) hold
    have grows : A.card < B.card := card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hvA (h.symm ▸ hvB)⟩)
    change k + 1 ≤ A.card at hcount
    change k + 1 + 1 ≤ B.card
    omega

omit [DecidableEq E] in
/-- Stabilization: after `|chainSupport|` rounds, one more relaxation pass leaves the
potential unchanged everywhere. -/
theorem chainPotential_fixpoint (I : DirectedSteiner V E) (v : V) :
    I.chainStep I.chainPotential v = I.chainPotential v := by
  apply le_antisymm
  · exact I.chainIter_antitone _ v
  · by_contra! h
    have hlower := I.card_chainSupport_of_threshold I.chainSupport.card
      (v := v) (a := I.chainIter (I.chainSupport.card + 1) v) le_rfl h
    have hupper := card_le_card (filter_subset
      (fun u => I.chainIter (I.chainSupport.card + 1) u ≤
        I.chainIter (I.chainSupport.card + 1) v) I.chainSupport)
    omega

omit [DecidableEq E] in
/-- `chainPotential` satisfies the edge-relaxation condition for every edge in `I.edges`. -/
theorem chainPotential_edge (I : DirectedSteiner V E) {e : E} (he : e ∈ I.edges)
    {v : V} (hv : v ∈ I.head e) :
    I.chainPotential v ≤ I.weight e + (I.tail e).sup I.chainPotential := by
  rw [← I.chainPotential_fixpoint v]
  exact I.chainStep_le_edge _ he hv

/-- L1 (computable bound): `chainLowerBound I ≤ I.cost F` for every feasible `F`. -/
theorem chainLowerBound_le_cost (I : DirectedSteiner V E) {F : Finset E} (hf : I.Feasible F) :
    I.chainLowerBound ≤ I.cost F := by
  apply Finset.sup_le
  intro t ht
  exact I.potential_le_cost F I.chainPotential (fun _ hs => I.chainIter_sources _ hs)
    (fun e he v hv => I.chainPotential_edge (hf.1 he) hv) t (hf.2 t ht)

/-- L1b (multi-target cost splitting): splitting each edge's cost (with common denominator
`scale`) across a family `js` of chain potentials yields a valid combined lower bound.
Proved directly from `potential_le_cost` and `SteinerSharing.sum_bounds`. -/
theorem split_potential_le_cost {J : Type*} (I : DirectedSteiner V E) (js : Finset J)
    (budget : J → E → ℕ) (d : J → V → ℕ) (pick : J → V) (scale : ℕ)
    (hpick : ∀ j ∈ js, pick j ∈ I.targets)
    (hprices : ∀ e ∈ I.edges, ∑ j ∈ js, budget j e ≤ scale * I.weight e)
    (hS : ∀ j ∈ js, ∀ s ∈ I.sources, d j s = 0)
    (hE : ∀ j ∈ js, ∀ e ∈ I.edges, ∀ v ∈ I.head e,
      d j v ≤ budget j e + (I.tail e).sup (d j))
    {F : Finset E} (hf : I.Feasible F) :
    ∑ j ∈ js, d j (pick j) ≤ scale * I.cost F := by
  apply I.sum_bounds js budget (fun j => d j (pick j)) scale hprices _ hf
  intro j hj G hg
  let I' : DirectedSteiner V E := { I with weight := budget j }
  have hr (v : V) (hv : I.Reach G v) : I'.Reach G v := by
    induction hv with
    | source hs => exact .source hs
    | fire he _ hv ih => exact .fire he ih hv
  exact I'.potential_le_cost G (d j) (hS j hj)
    (fun e he => hE j hj e (hg.1 he)) (pick j) (hr _ (hg.2 _ (hpick j hj)))

example : demo.chainLowerBound = 4 := by decide

end LeanLab.DirectedSteiner
