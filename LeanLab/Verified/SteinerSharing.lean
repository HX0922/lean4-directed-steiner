module

public import LeanLab.Verified.DirectedSteiner
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Joint lower bounds and mandatory facts for directed Steiner connectivity

A predicate on vertices gives one bit that becomes true as soon as a matching
vertex is reached. A table on several bits can give their joint value. Its
increments only have to be checked on the small projected state space.
-/

@[expose] public section

namespace LeanLab.DirectedSteiner

open Finset

variable {V E L : Type*} [DecidableEq V] [DecidableEq E]
  (I : DirectedSteiner V E)

/-! ## Which facts must already hold whenever another fact has been obtained? -/

/-- All selections are quantified over, including partial solutions. -/
def Requires (v u : V) : Prop :=
  ∀ F ⊆ I.edges, I.Reach F v → I.Reach F u

def avoiding (u : V) : Finset E := I.edges.filter fun e => u ∉ I.head e

/-- One closure computation per forbidden fact suffices for every query vertex.
The proof prunes inactive producers, so cycles and alternative producers are allowed. -/
theorem requires_iff (v u : V) :
    I.Requires v u ↔ u ∈ I.sources ∨ v ∉ I.closure (I.avoiding u) := by
  constructor
  · intro h
    by_cases hs : u ∈ I.sources
    · exact .inl hs
    right
    intro hv
    have hu := h _ (filter_subset _ _) ((I.mem_closure _).mp hv)
    cases hu with
    | source hm => exact hs hm
    | fire he _ hm => exact (mem_filter.mp he).2 hm
  · rintro (hs | hn) F hf hv
    · exact .source hs
    by_contra hu
    obtain ⟨hsub, hroot, _⟩ := I.active_spec F
    have incl : I.active F ⊆ I.avoiding u := by
      intro e he
      refine mem_filter.mpr ⟨hf (hsub he), fun hout => hu ?_⟩
      exact (hroot.reach _ (mem_union_right _ (mem_biUnion.mpr ⟨e, he, hout⟩))).mono hsub
    exact hn ((I.mem_closure _).mpr
      ((hroot.reach _ ((I.mem_closure F).mpr hv)).mono incl))

theorem closure_downward {F : Finset E} (hF : F ⊆ I.edges) {u v : V}
    (h : I.Requires v u) (hv : v ∈ I.closure F) : u ∈ I.closure F :=
  (I.mem_closure F).mpr (h F hF ((I.mem_closure F).mp hv))

theorem Rooted.closure_eq {I : DirectedSteiner V E} {F : Finset E} (hr : I.Rooted F) :
    I.closure F = I.available F := by
  apply Subset.antisymm (available_mono (I.active_spec F).1)
  exact fun _ hv => (I.mem_closure F).mpr (hr.reach _ hv)

/-- The next state depends just on the reached facts. Discard inactive purchases
before appending a new edge, since otherwise a dormant edge could wake up. -/
theorem closure_step (F : Finset E) (e : E) (ready : I.tail e ⊆ I.closure F) :
    I.closure (insert e (I.active F)) = I.closure F ∪ I.head e := by
  have root := (I.active_spec F).2.1
  have next : I.Rooted (insert e (I.active F)) := by
    by_cases he : e ∈ I.active F
    · rwa [insert_eq_of_mem he]
    · exact .add root he ready
  rw [next.closure_eq, closure, available, available, biUnion_insert,
    ← union_assoc, union_right_comm]

/-! ## A certificate on a finite number of shared bits -/

variable [DecidableEq L] (bits : Finset L) (matchesBit : L → V → Bool)

/-- A bit can denote a terminal, an intermediate fact, or crossing a threshold. -/
def seen (X : Finset V) : Finset L :=
  bits.filter fun i => ∃ v ∈ X, matchesBit i v = true

omit [DecidableEq V] [DecidableEq L] in
theorem seen_mono {X Y : Finset V} (h : X ⊆ Y) :
    seen bits matchesBit X ⊆ seen bits matchesBit Y := by
  intro i hi
  obtain ⟨hi, v, hv, hm⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi, v, h hv, hm⟩

theorem seen_union (X Y : Finset V) :
    seen bits matchesBit (X ∪ Y) = seen bits matchesBit X ∪ seen bits matchesBit Y := by
  ext i
  simp only [seen, mem_filter, mem_union]
  grind

/-- The projected table may have complementarities. Only upward jumps are charged.
The budget may be a share of the actual edge price. -/
def Checks (b : E → ℕ) (p : Finset L → ℕ) (lb : ℕ) : Prop :=
  p (seen bits matchesBit I.sources) = 0 ∧
  (∀ M ∈ bits.powerset, seen bits matchesBit I.targets ⊆ M → lb ≤ p M) ∧
  ∀ e ∈ I.edges, ∀ M ∈ bits.powerset, seen bits matchesBit (I.tail e) ⊆ M →
    p (M ∪ seen bits matchesBit (I.head e)) ≤ p M + b e

instance (b : E → ℕ) (p : Finset L → ℕ) (lb : ℕ) :
    Decidable (I.Checks bits matchesBit b p lb) := by
  unfold Checks
  infer_instance

variable {I bits matchesBit} {b : E → ℕ} {p : Finset L → ℕ} {lb : ℕ} {F : Finset E}

theorem Checks.rooted (h : I.Checks bits matchesBit b p lb)
    (hr : I.Rooted F) (hs : F ⊆ I.edges) :
    p (seen bits matchesBit (I.available F)) ≤ ∑ e ∈ F, b e := by
  induction hr with
  | empty => simp [available, h.1]
  | @add G e _ fresh ready ih =>
    obtain ⟨he, hg⟩ := insert_subset_iff.mp hs
    have step := h.2.2 e he (seen bits matchesBit (I.available G))
      (mem_powerset.mpr (filter_subset _ _)) (seen_mono _ _ ready)
    have shift : I.available (insert e G) = I.available G ∪ I.head e := by
      rw [available, available, biUnion_insert, ← union_assoc, union_right_comm]
    rw [shift, seen_union, sum_insert fresh, add_comm (b e)]
    exact step.trans (Nat.add_le_add_right (ih hg) _)

/-- Sound even if the chosen selection contains useless or cyclic edges. -/
theorem Checks.bound (h : I.Checks bits matchesBit b p lb)
    (hf : I.Feasible F) : lb ≤ ∑ e ∈ F, b e := by
  obtain ⟨hsub, hroot, _⟩ := I.active_spec F
  have targets := (I.connects_iff_subset_closure F).mp hf.2
  have goal := h.2.1 (seen bits matchesBit (I.closure F))
    (mem_powerset.mpr (filter_subset _ _)) (seen_mono _ _ targets)
  exact goal.trans ((h.rooted hroot (hsub.trans hf.1)).trans (sum_le_sum_of_subset hsub))

omit [DecidableEq V] [DecidableEq E] in
/-- The same bit or edge may occur in several projections. Shared budgets prevent
charging twice. Scaling by a common denominator also permits rational budgets. -/
theorem sum_bounds {J : Type*} (js : Finset J) (budget : J → E → ℕ)
    (lower : J → ℕ) (scale : ℕ)
    (prices : ∀ e ∈ I.edges, ∑ j ∈ js, budget j e ≤ scale * I.weight e)
    (valid : ∀ j ∈ js, ∀ G, I.Feasible G → lower j ≤ ∑ e ∈ G, budget j e)
    (hf : I.Feasible F) : ∑ j ∈ js, lower j ≤ scale * I.cost F := by
  calc
    _ ≤ ∑ j ∈ js, ∑ e ∈ F, budget j e := sum_le_sum fun j hj => valid j hj F hf
    _ = ∑ e ∈ F, ∑ j ∈ js, budget j e := sum_comm
    _ ≤ ∑ e ∈ F, scale * I.weight e := sum_le_sum fun e he => prices e (hf.1 he)
    _ = _ := by rw [cost, mul_sum]

omit [DecidableEq V] [DecidableEq E] [DecidableEq L] in
/-- Any nonnegative additive pricing of individual thresholds is bounded by
every fractional cut solution. `hit i e` means edge `e` crosses cut `i`.
Both prices and fractional selections may use common denominators. -/
theorem additive_le_fractional (bits : Finset L) (hit : L → E → Bool)
    (a : L → ℕ) (x : E → ℕ) (d q : ℕ)
    (row : ∀ i ∈ bits, q ≤ ∑ e ∈ I.edges, if hit i e then x e else 0)
    (col : ∀ e ∈ I.edges, (∑ i ∈ bits, if hit i e then a i else 0) ≤ d * I.weight e) :
    q * (∑ i ∈ bits, a i) ≤ d * (∑ e ∈ I.edges, I.weight e * x e) := by
  calc
    _ = ∑ i ∈ bits, q * a i := mul_sum _ _ _
    _ ≤ ∑ i ∈ bits, (∑ e ∈ I.edges, if hit i e then x e else 0) * a i :=
      sum_le_sum fun i hi => Nat.mul_le_mul_right _ (row i hi)
    _ = ∑ e ∈ I.edges, (∑ i ∈ bits, if hit i e then a i else 0) * x e := by
      simp only [sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      simp only [Nat.mul_comm]
    _ ≤ ∑ e ∈ I.edges, d * I.weight e * x e :=
      sum_le_sum fun e he => Nat.mul_le_mul_right _ (col e he)
    _ = _ := by simp only [mul_sum, Nat.mul_assoc]

/-! ## A strict gap over the full fractional cut bound -/

namespace SharingExample

/-- Edge `i` gives every terminal except `i`, for two units of cost. -/
def tri : DirectedSteiner ℕ ℕ where
  edges := {1, 2, 3}
  tail _ := {0}
  head e := ({1, 2, 3} : Finset ℕ).erase e
  weight _ := 2
  sources := {0}
  targets := {1, 2, 3}

def value (M : Finset ℕ) : ℕ :=
  if M = ∅ then 0 else if M = tri.targets then 4 else 2

theorem four {F : Finset ℕ} (hf : tri.Feasible F) : 4 ≤ tri.cost F := by
  have h : tri.Checks tri.targets (fun i v => i == v) tri.weight value 4 := by decide
  exact h.bound hf

/-- The matching upper bound uses only the two proposed edges. -/
theorem best_pair : tri.Optimal {1, 2} ∧ tri.cost {1, 2} = 4 := by
  have hc : tri.cost {1, 2} = 4 := by decide
  refine ⟨⟨⟨by decide, (tri.connects_iff_subset_closure _).mpr (by decide)⟩, ?_⟩, hc⟩
  exact fun _ hf => hc.le.trans (four hf)

/-- Fractional selection `x e / q`, expressed with a common denominator. -/
def Cuts (x : ℕ → ℕ) (q : ℕ) : Prop :=
  ∀ X : Finset ℕ, tri.sources ⊆ X → ¬ tri.targets ⊆ X →
    q ≤ ∑ e ∈ tri.edges, if tri.tail e ⊆ X ∧ ¬ tri.head e ⊆ X then x e else 0

/-- The vector (1/2,1/2,1/2) satisfies *every* cut and costs 3. -/
theorem half_feasible : Cuts (fun _ => 1) 2 ∧
    (∑ e ∈ tri.edges, tri.weight e * 1) = 2 * 3 := by
  refine ⟨?_, by decide⟩
  have twice : ∀ t ∈ tri.targets,
      2 ≤ ∑ e ∈ tri.edges, if t ∈ tri.head e then 1 else 0 := by decide
  intro X hs ht
  obtain ⟨t, ht, hx⟩ := Finset.not_subset.mp ht
  refine (twice t ht).trans (sum_le_sum fun e _ => ?_)
  split
  · rename_i he
    exact le_of_eq (ite_eq_left (show tri.tail e ⊆ X ∧ ¬ tri.head e ⊆ X from
      ⟨hs, fun sub => hx (sub he)⟩)).symm
  · exact Nat.zero_le _

/-- The three cuts each omitting a single terminal prove the converse LP bound. -/
theorem cut_lower {x : ℕ → ℕ} {q : ℕ} (h : Cuts x q) :
    3 * q ≤ ∑ e ∈ tri.edges, tri.weight e * x e := by
  have h₁ := h {0, 2, 3} (by decide) (by decide)
  have h₂ := h {0, 1, 3} (by decide) (by decide)
  have h₃ := h {0, 1, 2} (by decide) (by decide)
  simp +decide [tri] at h₁ h₂ h₃ ⊢
  omega

end SharingExample

end LeanLab.DirectedSteiner
