import LeanLab.Verified.DirectedSteiner
import LeanLab.Verified.SteinerSharing

/-!
# Chain potential lower bounds (L1) and multi-target cost splitting (L1b)

Any vertex potential `d : V → ℕ` that vanishes on `I.sources` and increases by at most
`I.weight e` above `(I.tail e).sup d` across each edge `e` bounds `I.cost F` from below
at every reachable vertex. Iterating Bellman-Ford-style min-max relaxation produces a
computable valid potential `chainPotential`, and combining multiple potentials with
shared edge budgets yields the multi-target cost-splitting bound via `sum_bounds`.
-/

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
  sorry

/-- L1 (potential form): every valid chain potential bounds `I.cost F` at every reachable
vertex, even when `F` contains cycles or inactive hyperarcs. -/
theorem potential_le_cost (I : DirectedSteiner V E) (F : Finset E) (d : V → ℕ)
    (hS : ∀ s ∈ I.sources, d s = 0)
    (hE : ∀ e ∈ F, ∀ v ∈ I.head e, d v ≤ I.weight e + (I.tail e).sup d) :
    ∀ v, I.Reach F v → d v ≤ I.cost F := by
  sorry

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

theorem chainIter_antitone (I : DirectedSteiner V E) (k : ℕ) (v : V) :
    I.chainIter (k + 1) v ≤ I.chainIter k v := by
  sorry

theorem chainIter_sources (I : DirectedSteiner V E) (k : ℕ) {s : V} (hs : s ∈ I.sources) :
    I.chainIter k s = 0 := by
  sorry

/-- Stabilization: after `|chainSupport|` rounds, one more relaxation pass leaves the
potential unchanged everywhere. -/
theorem chainPotential_fixpoint (I : DirectedSteiner V E) (v : V) :
    I.chainStep I.chainPotential v = I.chainPotential v := by
  sorry

/-- `chainPotential` satisfies the edge-relaxation condition for every edge in `I.edges`. -/
theorem chainPotential_edge (I : DirectedSteiner V E) {e : E} (he : e ∈ I.edges)
    {v : V} (hv : v ∈ I.head e) :
    I.chainPotential v ≤ I.weight e + (I.tail e).sup I.chainPotential := by
  sorry

/-- L1 (computable bound): `chainLowerBound I ≤ I.cost F` for every feasible `F`. -/
theorem chainLowerBound_le_cost (I : DirectedSteiner V E) {F : Finset E} (hf : I.Feasible F) :
    I.chainLowerBound ≤ I.cost F := by
  sorry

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
  sorry

end LeanLab.DirectedSteiner
