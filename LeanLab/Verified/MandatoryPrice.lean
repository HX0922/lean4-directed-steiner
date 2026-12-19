module

public import LeanLab.Verified.ChainPotential
public import LeanLab.Verified.SteinerSharing
public import Mathlib.Data.Finset.Sort

/-!
# Submodular certificates and mandatory prices

A nondecreasing set function with diminishing increments bounds all executions
once the increment on each hyperedge fits the budget. In the modular case below
each necessary fact is priced only if every producer is a singleton operation.
We can spend the residual budget on a chain potential and detect equality with
the mandatory price by a single further closure, even in the presence of ties.
-/

@[expose] public section

namespace LeanLab.DirectedSteiner

open Finset

section
variable {V E : Type*} [DecidableEq V] [DecidableEq E] (I : DirectedSteiner V E)

/-- Diminishing increments, in a form that applies to an entire hyperedge head. -/
def Diminishing (f : Finset V → ℕ) : Prop :=
  ∀ ⦃X Y : Finset V⦄, X ⊆ Y → ∀ H, f (Y ∪ H) - f Y ≤ f (X ∪ H) - f X

/-- A local check suffices even when the demand includes required intermediates.
The budget may reserve just part of the price of each selected operation. -/
theorem polymatroid_budget {F : Finset E} (hf : I.Feasible F)
    (f : Finset V → ℕ) (hm : Monotone f) (hd : Diminishing f) (b : E → ℕ)
    (hprice : ∀ e ∈ I.edges,
      f (I.sources ∪ I.tail e ∪ I.head e) - f (I.sources ∪ I.tail e) ≤ b e)
    {D : Finset V} (hD : D ⊆ I.closure F) :
    f D - f I.sources ≤ ∑ e ∈ F, b e := by
  have rooted : ∀ G, I.Rooted G → G ⊆ I.edges →
      f (I.available G) ≤ f I.sources + ∑ e ∈ G, b e := by
    intro G hr
    induction hr with
    | empty => simp [available]
    | @add G e _ hnew ready ih =>
      intro hs
      obtain ⟨he, hg⟩ := insert_subset_iff.mp hs
      have hx : I.sources ∪ I.tail e ⊆ I.available G := union_subset subset_union_left ready
      have hinc := (hd hx (I.head e)).trans (hprice e he)
      have hstep : I.available (insert e G) = I.available G ∪ I.head e := by
        rw [available, available, biUnion_insert, ← union_assoc, union_right_comm]
      rw [hstep, sum_insert hnew]
      specialize ih hg
      omega
  obtain ⟨hs, hr, _⟩ := I.active_spec F
  apply Nat.sub_le_iff_le_add'.mpr
  exact (hm hD).trans ((rooted _ hr (hs.trans hf.1)).trans
    (Nat.add_le_add_left (sum_le_sum_of_subset hs) _))

/-- Multiplying the price by a common denominator allows rational certificates.
No normalization at the empty set is needed. -/
theorem polymatroid_le_cost {F : Finset E} (hf : I.Feasible F)
    (f : Finset V → ℕ) (hm : Monotone f) (hd : Diminishing f) (scale : ℕ)
    (hprice : ∀ e ∈ I.edges,
      f (I.sources ∪ I.tail e ∪ I.head e) - f (I.sources ∪ I.tail e) ≤ scale * I.weight e) :
    f (I.sources ∪ I.targets) - f I.sources ≤ scale * I.cost F := by
  rw [cost, mul_sum]
  exact I.polymatroid_budget hf f hm hd _ hprice (union_subset subset_union_left
    ((I.connects_iff_subset_closure F).mp hf.2))

/-- Non-source facts whose producer deletion blocks at least one target. -/
def requiredFacts : Finset V :=
  (I.closure I.edges \ I.sources).filter fun v => ¬ I.targets ⊆ I.closure (I.avoiding v)

theorem requiredFacts_subset {F : Finset E} (hf : I.Feasible F) :
    I.requiredFacts ⊆ I.closure F := by
  intro v hv
  obtain ⟨t, ht, hmiss⟩ := Finset.not_subset.mp (mem_filter.mp hv).2
  exact (I.mem_closure F).mpr (((I.requires_iff t v).mpr (Or.inr hmiss)) F hf.1 (hf.2 t ht))

namespace MandatoryPrice

-- An individual price on a fact is unsafe if a producer can supply several
-- facts simultaneously. Such a producer forces the fee of each output to zero.
def quote (e : E) : ℕ := if (I.head e).card = 1 then I.weight e else 0

def fee (v : V) : ℕ :=
  if v ∈ I.requiredFacts then
    (insert (I.cost I.edges) ((I.edges.filter fun e => v ∈ I.head e).image
      (quote I))).min' (insert_nonempty _ _)
  else 0

def value (X : Finset V) : ℕ := ∑ v ∈ X, fee I v

def bill (e : E) : ℕ := value I (I.head e)

def floorCost : ℕ := value I I.requiredFacts

def tightEdges : Finset E := I.edges.filter fun e => bill I e = I.weight e

private theorem fee_le {e : E} (he : e ∈ I.edges) {v : V} (hv : v ∈ I.head e) :
    fee I v ≤ quote I e := by
  unfold fee
  split
  · exact min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨he, hv⟩)))
  · exact Nat.zero_le _

private theorem bill_zero {e : E} (he : e ∈ I.edges) (hm : (I.head e).card ≠ 1) :
    bill I e = 0 := by
  apply sum_eq_zero
  intro v hv
  exact Nat.eq_zero_of_le_zero (by simpa [quote, hm] using fee_le I he hv)

theorem bill_le {e : E} (he : e ∈ I.edges) : bill I e ≤ I.weight e := by
  by_cases h : (I.head e).card = 1
  · obtain ⟨v, hv⟩ := card_eq_one.mp h
    simpa [bill, value, hv, quote] using fee_le I he (v := v) (by simp [hv])
  · rw [bill_zero I he h]
    exact Nat.zero_le _

private theorem diminishing : Diminishing (value I) := by
  intro X Y h H
  have hx := sum_union_inter (s₁ := X) (s₂ := H) (f := fee I)
  have hy := sum_union_inter (s₁ := Y) (s₂ := H) (f := fee I)
  have hm : ∑ v ∈ X ∩ H, fee I v ≤ ∑ v ∈ Y ∩ H, fee I v :=
    sum_le_sum_of_subset (inter_subset_inter h Subset.rfl)
  unfold value
  omega

private theorem value_mono : Monotone (value I) :=
  fun _ _ h => sum_le_sum_of_subset h

private theorem value_le (X : Finset V) : value I X ≤ floorCost I := by
  have h : value I (X ∩ I.requiredFacts) = value I X := by
    refine sum_subset inter_subset_left fun v hv hn => ?_
    have hmiss : v ∉ I.requiredFacts := fun h => hn (mem_inter.mpr ⟨hv, h⟩)
    simp [fee, hmiss]
  rw [← h]
  exact value_mono I inter_subset_right

theorem reserved_le {F : Finset E} (hf : I.Feasible F) :
    floorCost I ≤ ∑ e ∈ F, bill I e := by
  have hs : value I I.sources = 0 := by
    apply sum_eq_zero
    intro v hv
    have hn : v ∉ I.requiredFacts :=
      fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hv
    simp [fee, hn]
  have hp : ∀ e ∈ I.edges, value I (I.sources ∪ I.tail e ∪ I.head e) -
      value I (I.sources ∪ I.tail e) ≤ bill I e := by
    intro e _
    apply Nat.sub_le_iff_le_add'.mpr
    exact (Nat.le_add_right _ _).trans
      (sum_union_inter (s₁ := I.sources ∪ I.tail e) (s₂ := I.head e) (f := fee I)).le
  simpa only [floorCost, hs, Nat.sub_zero] using I.polymatroid_budget hf (value I)
    (value_mono I) (diminishing I) _ hp (I.requiredFacts_subset hf)

theorem floorCost_le_cost {F : Finset E} (hf : I.Feasible F) : floorCost I ≤ I.cost F :=
  (reserved_le I hf).trans (sum_le_sum fun _ he => bill_le I (hf.1 he))

def residual : DirectedSteiner V E :=
  { I with weight := fun e => I.weight e - bill I e }

/-- The same operation cannot be charged in full for both the mandatory facts
and the chain. Only the part left after paying the bill is available. -/
def bound : ℕ := floorCost I + (residual I).chainLowerBound

theorem bound_le_cost {F : Finset E} (hf : I.Feasible F) : bound I ≤ I.cost F := by
  have hr : (residual I).Feasible F := ⟨hf.1, ((residual I).connects_iff_coversCuts F).mpr
    ((I.connects_iff_coversCuts F).mp hf.2)⟩
  refine (Nat.add_le_add (reserved_le I hf) ((residual I).chainLowerBound_le_cost hr)).trans ?_
  rw [cost, cost, ← sum_add_distrib]
  exact sum_le_sum fun e he => (Nat.add_sub_of_le (bill_le I (hf.1 he))).le

private theorem step (G : Finset E) (e : E) :
    I.available (insert e G) = I.available G ∪ I.head e := by
  rw [available, available, biUnion_insert, ← union_assoc, union_right_comm]

-- Keep all useful zero-cost operations. A useful positive tight operation
-- must have a single new output, whose price pays exactly for that step.
private theorem prune_tight {G : Finset E} (hr : I.Rooted G) (hs : G ⊆ tightEdges I) :
    ∃ H ⊆ G, I.Rooted H ∧ I.available H = I.available G ∧
      I.cost H ≤ value I (I.available G) := by
  induction hr with
  | empty => exact ⟨∅, Subset.rfl, .empty, rfl, by simp [cost]⟩
  | @add G e _ fresh ready ih =>
    obtain ⟨he, hsub⟩ := insert_subset_iff.mp hs
    obtain ⟨hedge, heq⟩ := mem_filter.mp he
    obtain ⟨H, hH, hroot, hav, hc⟩ := ih hsub
    rw [step]
    by_cases redundant : I.head e ⊆ I.available G
    · rw [union_eq_left.mpr redundant]
      exact ⟨H, hH.trans (subset_insert _ _), hroot, hav, hc⟩
    have hn : e ∉ H := fun h => fresh (hH h)
    refine ⟨insert e H, insert_subset_insert _ hH,
      .add hroot hn (by rwa [hav]), by rw [step, hav], ?_⟩
    rw [cost, sum_insert hn]
    by_cases hzero : I.weight e = 0
    · rw [hzero, zero_add]
      exact hc.trans (value_mono I subset_union_left)
    have hsingle : (I.head e).card = 1 :=
      of_not_not fun h => hzero (heq.symm.trans (bill_zero I hedge h))
    obtain ⟨v, hv⟩ := card_eq_one.mp hsingle
    have hnew : v ∉ I.available G := by simpa [hv] using redundant
    have hw : I.weight e = fee I v := by simpa [bill, value, hv] using heq.symm
    rw [hv, union_singleton, value, sum_insert hnew, hw]
    exact Nat.add_le_add_left hc _

/-- Exact decidable class. The mandatory floor is attained iff the targets
are reachable using all tight operations. Tied producers are tested together,
so choosing an unexecutable representative cannot create a false negative. -/
theorem optimum_eq_floor_iff :
    I.optimum = ↑(floorCost I) ↔ I.targets ⊆ I.closure (tightEdges I) := by
  rw [optimum_eq_iff]
  constructor
  · rintro ⟨F, hopt, heq⟩
    have hf := hopt.1
    have hsum : ∑ e ∈ F, bill I e = ∑ e ∈ F, I.weight e :=
      le_antisymm (sum_le_sum fun e he => bill_le I (hf.1 he))
        (heq.le.trans (reserved_le I hf))
    have hall := (sum_eq_sum_iff_of_le (fun e he => bill_le I (hf.1 he))).mp hsum
    have hs : F ⊆ tightEdges I := fun e he => mem_filter.mpr ⟨hf.1 he, hall e he⟩
    exact (I.connects_iff_subset_closure _).mp fun t ht => (hf.2 t ht).mono hs
  · intro h
    obtain ⟨hsub, hroot, _⟩ := I.active_spec (tightEdges I)
    obtain ⟨H, hs, hr, hav, hc⟩ := prune_tight I hroot hsub
    have hf : I.Feasible H := by
      refine ⟨hs.trans (hsub.trans (filter_subset _ _)), ?_⟩
      intro v hv
      exact hr.reach v (by rw [hav]; exact h hv)
    have upper := hc.trans (value_le I _)
    exact ⟨H, ⟨hf, fun _ hg => upper.trans (floorCost_le_cost I hg)⟩,
      le_antisymm upper (floorCost_le_cost I hf)⟩

/-! ## Recover an actual cheapest selection with at most one deletion per edge -/

def trim : Finset E → List E → Finset E
  | F, [] => F
  | F, e :: es =>
    if I.targets ⊆ I.closure (F.erase e) then trim (F.erase e) es else trim F es

private theorem trim_spec (L : List E) {F : Finset E} (hc : I.Connects F) :
    trim I F L ⊆ F ∧ I.Connects (trim I F L) ∧
    ∀ G ⊆ trim I F L, I.Connects G → ∀ e ∈ L, e ∈ trim I F L → e ∈ G := by
  induction L generalizing F with
  | nil => exact ⟨Subset.rfl, hc, by simp⟩
  | cons e es ih =>
    rw [trim]
    split
    · rename_i h
      obtain ⟨hs, ht, hmin⟩ := ih ((I.connects_iff_subset_closure _).mpr h)
      refine ⟨hs.trans (erase_subset _ _), ht, fun G hg hG x hx hmem => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ((mem_erase.mp (hs hmem)).1 rfl).elim
      · exact hmin G hg hG x hx hmem
    · rename_i h
      obtain ⟨hs, ht, hmin⟩ := ih hc
      refine ⟨hs, ht, fun G hg hG x hx hmem => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · by_contra hx
        apply h
        apply (I.connects_iff_subset_closure _).mp
        exact fun t htarget => (hG t htarget).mono (subset_erase.mpr ⟨hg.trans hs, hx⟩)
      · exact hmin G hg hG x hx hmem

end MandatoryPrice
end

namespace MandatoryPrice

variable {V E : Type*} [DecidableEq V] [LinearOrder E] (I : DirectedSteiner V E)

/-- Test the tight subgraph and, on success, remove redundant producers.
Failure means the floor cannot be attained. A pricier solution may exist. -/
def solve : Option (Finset E) :=
  if I.targets ⊆ I.closure (tightEdges I) then
    some (trim I (tightEdges I) ((tightEdges I).sort (· ≤ ·)))
  else none

theorem solve_isSome_iff :
    (solve I).isSome = true ↔ I.optimum = ↑(floorCost I) := by
  rw [optimum_eq_floor_iff, solve]
  split <;> simp_all

theorem solve_sound {F : Finset E} (h : solve I = some F) :
    I.Optimal F ∧ I.cost F = floorCost I := by
  rw [solve] at h
  split at h
  · rename_i hc
    cases Option.some.inj h
    obtain ⟨hs, hconn, hmin⟩ := trim_spec I ((tightEdges I).sort (· ≤ ·))
      ((I.connects_iff_subset_closure _).mpr hc)
    let G := trim I (tightEdges I) ((tightEdges I).sort (· ≤ ·))
    have hf : I.Feasible G := ⟨hs.trans (filter_subset _ _), hconn⟩
    obtain ⟨hact, hr, _⟩ := I.active_spec G
    obtain ⟨H, hH, hroot, hav, hcost⟩ := prune_tight I hr (hact.trans hs)
    have hgood : I.Connects H := by
      intro v hv
      exact hroot.reach v (by rw [hav]; exact (I.mem_closure G).mpr (hconn v hv))
    have heq : G = H := Subset.antisymm
      (fun e he => hmin H (hH.trans hact) hgood e ((mem_sort _).mpr (hs he)) he)
      (hH.trans hact)
    have hupper : I.cost G ≤ floorCost I := heq.symm ▸ hcost.trans (value_le I _)
    exact ⟨⟨hf, fun _ hK => hupper.trans (floorCost_le_cost I hK)⟩,
      le_antisymm hupper (floorCost_le_cost I hf)⟩
  · contradiction

end MandatoryPrice
end LeanLab.DirectedSteiner
