module

public import LeanLab.Verified.CutPacking

/-!
# Certifying an integrality gap from three interacting cuts

On a support H, three cuts have crossing pairs ab, bc and ac. Every integral
solution in H must pay for one of the three cuts twice. Edges outside H can
be excluded by a price bound. Single-edge deletion tests also give a compact
certificate for a half-integral solution to the *full* cut relaxation.
-/

@[expose] public section

namespace LeanLab.DirectedSteiner

open Finset

variable {V E J : Type*} [DecidableEq V] [DecidableEq E]
  (I : DirectedSteiner V E) {H F : Finset E} {js : Finset J}
  {X : J → Finset V} {y : J → ℕ} {a b c : E} {k : ℕ}

omit [DecidableEq V] [DecidableEq E] in
private theorem crossing_in (hF : I.Connects F) {U : Finset V}
    (hs : I.sources ⊆ U) (ht : ¬ I.targets ⊆ U) :
    ∃ e ∈ F, I.tail e ⊆ U ∧ ¬ I.head e ⊆ U := by
  obtain ⟨e, he, hin, hout⟩ := (I.connects_iff_coversCuts F).mp hF (↑U)
    (coe_subset.mpr hs) (fun h => ht (coe_subset.mp h))
  exact ⟨e, he, coe_subset.mp hin, fun h => hout (coe_subset.mpr h)⟩

/-- A cut after deleting a mandatory edge charges only that edge. If a set
of such edges already connects the targets, its cost is simultaneously optimal
for the integer and fractional problems for every nonnegative price vector. -/
theorem mandatoryEdges_le_fracCost
    (hm : ∀ e ∈ H, ¬ I.targets ⊆ I.closure (I.edges.erase e))
    {x : E → ℕ} {q : ℕ} (hx : CutFeasible I x q) (hsub : H ⊆ I.edges) :
    q * I.cost H ≤ fracCost I x := by
  rw [cost, mul_sum, fracCost]
  apply le_trans _ (sum_le_sum_of_subset hsub)
  apply sum_le_sum
  intro e he
  let U := I.closure (I.edges.erase e)
  have hu : I.sources ⊆ U := fun v h => (I.mem_closure _).mpr (.source h)
  have hle := hx U hu (hm e he)
  rw [sum_eq_single_of_mem e (hsub he)] at hle
  · rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (hle.trans (by split <;> simp))
  · intro b hb hne
    split
    · next h =>
      exact (h.2 fun v hv => (I.mem_closure _).mpr
        (.fire (mem_erase.mpr ⟨hne, hb⟩) (fun u hu => (I.mem_closure _).mp (h.1 hu)) hv)).elim
    · rfl

private theorem pair_sum_le {f : E → ℕ} (ha : a ∈ F) (hb : b ∈ F) (hne : a ≠ b) :
    f a + f b ≤ ∑ e ∈ F, f e := by
  have hsub : ({a,b} : Finset E) ⊆ F := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    exact he.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)
  simpa [hne] using (sum_le_sum_of_subset hsub (f := f))

/-- Every relevant cut meets H. If the first crossing edge has half weight,
there is a second one because the first can be deleted. -/
theorem cutFeasible_of_deletions (hH : I.Feasible H) {x : E → ℕ}
    (hpos : ∀ e ∈ H, 1 ≤ x e)
    (hdel : ∀ e ∈ H, x e < 2 → I.targets ⊆ I.closure (H.erase e)) :
    CutFeasible I x 2 := by
  intro U hs ht
  let f (e : E) := if I.tail e ⊆ U ∧ ¬ I.head e ⊆ U then x e else 0
  change 2 ≤ ∑ e ∈ I.edges, f e
  obtain ⟨a, ha, hax⟩ := I.crossing_in hH.2 hs ht
  have hfa : f a = x a := ite_eq_left hax
  by_cases h : x a < 2
  · obtain ⟨b, hb, hbx⟩ := I.crossing_in
      ((I.connects_iff_subset_closure _).mpr (hdel a ha h)) hs ht
    obtain ⟨hne, hb'⟩ := mem_erase.mp hb
    apply le_trans _ (pair_sum_le (f := f) (hH.1 ha) (hH.1 hb') (Ne.symm hne))
    rw [hfa, show f b = x b from ite_eq_left hbx]
    exact Nat.add_le_add (hpos a ha) (hpos b hb')
  · exact (Nat.le_of_not_gt h).trans (hfa ▸ single_le_sum
      (f := f) (fun _ _ => Nat.zero_le _) (hH.1 ha))

/-- A priced source side with exactly these two crossing edges in H. -/
def PairCut (H : Finset E) (js : Finset J) (X : J → Finset V) (y : J → ℕ)
    (k : ℕ) (a b : E) : Prop :=
  ∃ j ∈ js, k ≤ y j ∧
    H.filter (fun e => I.tail e ⊆ X j ∧ ¬ I.head e ⊆ X j) = {a,b}

instance : Decidable (I.PairCut H js X y k a b) := by
  unfold PairCut
  infer_instance

/-- When excluded edges cost at least the whole packing, we only need to
compute the cut incidence matrix on the small support. -/
theorem packing_of_support (hcuts : ∀ j ∈ js, I.sources ⊆ X j ∧ ¬ I.targets ⊆ X j)
    (hin : ∀ e ∈ H, ∑ j ∈ js, I.cutDebit X y e j ≤ I.weight e)
    (hout : ∀ e ∈ I.edges, e ∉ H → (∑ j ∈ js, y j) + k ≤ I.weight e) :
    I.IsCutPacking js X y 1 := by
  refine ⟨hcuts, fun e he => ?_⟩
  rw [one_mul]
  by_cases h : e ∈ H
  · exact hin e h
  apply le_trans _ ((Nat.le_add_right _ k).trans (hout e he h))
  exact sum_le_sum fun j _ => by unfold cutDebit; split <;> simp

private theorem pairCut_charge (hp : I.IsCutPacking js X y 1)
    (hf : I.Feasible F) (hs : F ⊆ H) (hne : a ≠ b) (h : I.PairCut H js X y k a b) :
    (a ∈ F ∨ b ∈ F) ∧ (a ∈ F → b ∈ F → (∑ j ∈ js, y j) + k ≤ I.cost F) := by
  classical
  obtain ⟨j, hj, hjk, hpairs⟩ := h
  have pairs (e : E) : (e ∈ H ∧ I.tail e ⊆ X j ∧ ¬ I.head e ⊆ X j) ↔ e = a ∨ e = b := by
    simpa using Iff.of_eq (congrArg (fun T : Finset E => e ∈ T) hpairs)
  have hit (i : J) (hi : i ∈ js) := I.crossing_in hf.2 (hp.1 i hi).1 (hp.1 i hi).2
  constructor
  · obtain ⟨e, he, hc⟩ := hit j hj
    rcases (pairs e).mp ⟨hs he, hc⟩ with rfl | rfl
    · exact Or.inl he
    · exact Or.inr he
  intro ha hb
  calc
    _ = ∑ i ∈ js, (y i + if i = j then k else 0) := by simp [sum_add_distrib, hj]
    _ ≤ ∑ i ∈ js, ∑ e ∈ F, I.cutDebit X y e i := by
      apply sum_le_sum
      intro i hi
      by_cases hij : i = j
      · subst i
        apply le_trans _ (pair_sum_le (f := fun e => I.cutDebit X y e j) ha hb hne)
        have ca := ((pairs a).mpr (Or.inl rfl)).2
        have cb := ((pairs b).mpr (Or.inr rfl)).2
        simpa [cutDebit, ca, cb] using hjk
      obtain ⟨e, he, hc⟩ := hit i hi
      apply le_trans _ (single_le_sum (f := fun e => I.cutDebit X y e i)
        (fun _ _ => Nat.zero_le _) he)
      simp [hij, cutDebit, hc]
    _ ≤ I.cost F := by
      rw [sum_comm, cost]
      exact sum_le_sum fun e he => by simpa using hp.2 e (hf.1 he)

/-- One pair must be purchased in full. Its price is counted a second time. -/
theorem triangle_le_cost (hp : I.IsCutPacking js X y 1)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (pab : I.PairCut H js X y k a b) (pbc : I.PairCut H js X y k b c)
    (pac : I.PairCut H js X y k a c)
    (hout : ∀ e ∈ I.edges, e ∉ H → (∑ j ∈ js, y j) + k ≤ I.weight e)
    (hf : I.Feasible F) : (∑ j ∈ js, y j) + k ≤ I.cost F := by
  by_cases hs : F ⊆ H
  · obtain ⟨h₁, p₁⟩ := I.pairCut_charge hp hf hs hab pab
    obtain ⟨h₂, p₂⟩ := I.pairCut_charge hp hf hs hbc pbc
    obtain ⟨h₃, p₃⟩ := I.pairCut_charge hp hf hs hac pac
    rcases h₁ with ha | hb
    · exact h₂.elim (p₁ ha) (p₃ ha)
    · exact h₃.elim (fun ha => p₁ ha hb) (p₂ hb)
  obtain ⟨e, he, heH⟩ := not_subset.mp hs
  exact (hout e (hf.1 he) heH).trans
    (single_le_sum (f := I.weight) (fun _ _ => Nat.zero_le _) he)

end LeanLab.DirectedSteiner
