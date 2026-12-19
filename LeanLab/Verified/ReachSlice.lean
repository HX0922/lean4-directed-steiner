module

public import LeanLab.Verified.CutPacking

/-!
# Certifying a forward and backward reduction

A retained edge set K needs only a forward-closed envelope R and a local
check: every enabled producer of a target or a retained input belongs to K.
Both sets may overestimate what is needed. Edge and vertex names are preserved.
The conclusions hold for parallel edges, arbitrary heads, cycles and empty tails.
-/

@[expose] public section

namespace LeanLab.DirectedSteiner

open Finset

variable {V E J : Type*} [DecidableEq V] [DecidableEq E]
  (I : DirectedSteiner V E) (R : Finset V) (K : Finset E)

/-- Only targets and the inputs of retained edges can require a source. -/
def sliceInputs : Finset V := I.targets ∪ K.biUnion I.tail

def reachSlice : DirectedSteiner V E :=
  { I with edges := K, sources := I.sources ∩ I.sliceInputs K }

/-- The envelope is forward closed and producers of needed vertices are kept. -/
def CoversInputs (needed : Finset V) : Prop :=
  K ⊆ I.edges ∧ I.sources ⊆ R ∧
    ∀ e ∈ I.edges, I.tail e ⊆ R → I.head e ⊆ R ∧
      ∀ v ∈ I.head e, v ∈ needed → e ∈ K

-- Share the union of the retained inputs across every output test.
@[noinline] instance (needed : Finset V) : Decidable (I.CoversInputs R K needed) := by
  unfold CoversInputs
  infer_instance

/-- A certificate check independent of the pruning algorithm. -/
def ValidSlice : Prop := I.CoversInputs R K (I.sliceInputs K)

instance : Decidable (I.ValidSlice R K) := by
  unfold ValidSlice
  infer_instance

variable {I R K} {F : Finset E}

section Backward

/-- The usual intersection of forward-enabled edges and backward producers.
One may search backward over all edges or just the forward-enabled ones. -/
def doublyReachable (I : DirectedSteiner V E) (B : Finset V) : Finset E :=
  I.edges.filter fun e =>
    I.tail e ⊆ I.closure I.edges ∧ ∃ v ∈ I.head e, v ∈ B

theorem validSlice_of_backward (I : DirectedSteiner V E) (B : Finset V)
    (ht : I.targets ⊆ B)
    (back : ∀ e ∈ I.edges, I.tail e ⊆ I.closure I.edges →
      ∀ v ∈ I.head e, v ∈ B → I.tail e ⊆ B) :
    I.ValidSlice (I.closure I.edges) (I.doublyReachable B) := by
  have hs : I.sliceInputs (I.doublyReachable B) ⊆ B := by
    apply union_subset ht
    intro u hu
    obtain ⟨e, he, hmem⟩ := mem_biUnion.mp hu
    obtain ⟨he, hr, v, hv, hb⟩ := mem_filter.mp he
    exact back e he hr v hv hb hmem
  refine ⟨filter_subset _ _, fun s h => (I.mem_closure _).mpr (.source h), ?_⟩
  intro e he htail
  exact ⟨fun _ hv => (I.mem_closure _).mpr (.fire he
    (fun _ hu => (I.mem_closure _).mp (htail hu)) hv),
    fun v hv hi => mem_filter.mpr ⟨he, htail, v, hv, hs hi⟩⟩

end Backward

omit [DecidableEq E] in
private theorem tail_mem_sliceInputs {e : E} (he : e ∈ K) :
    I.tail e ⊆ I.sliceInputs K := fun _ hv =>
  mem_union_right _ (mem_biUnion.mpr ⟨e, he, hv⟩)

/-- Project any feasible choice by dropping the omitted edges. -/
theorem ValidSlice.project (h : I.ValidSlice R K) (hf : I.Feasible F) :
    (I.reachSlice K).Feasible (F ∩ K) := by
  have step : ∀ v, I.Reach F v →
      v ∈ R ∧ (v ∈ I.sliceInputs K → (I.reachSlice K).Reach (F ∩ K) v) := by
    intro v hv
    induction hv with
    | source hs => exact ⟨h.2.1 hs, fun hb => .source (mem_inter.mpr ⟨hs, hb⟩)⟩
    | @fire e v he _ hv ih =>
      have hc := h.2.2 e (hf.1 he) (fun u hu => (ih u hu).1)
      refine ⟨hc.1 hv, fun hb => ?_⟩
      have hk := hc.2 v hv hb
      exact .fire (mem_inter.mpr ⟨he, hk⟩)
        (fun u hu => (ih u hu).2 (tail_mem_sliceInputs hk hu)) hv
  exact ⟨inter_subset_right, fun t ht => (step t (hf.2 t ht)).2 (mem_union_left _ ht)⟩

omit [DecidableEq E] in
theorem ValidSlice.feasible (h : I.ValidSlice R K)
    (hf : (I.reachSlice K).Feasible F) : I.Feasible F := by
  refine ⟨hf.1.trans h.1, fun t ht => ?_⟩
  have ht' := hf.2 t ht
  clear ht
  induction ht' with
  | source hs => exact .source (mem_inter.mp hs).1
  | fire he _ hv ih => exact .fire he ih hv

/-- A solution certified optimal on the slice is optimal on the full graph. -/
theorem ValidSlice.optimal (h : I.ValidSlice R K)
    (ho : (I.reachSlice K).Optimal F) : I.Optimal F := by
  refine ⟨h.feasible ho.1, fun G hg => (ho.2 _ (h.project hg)).trans ?_⟩
  exact sum_le_sum_of_subset inter_subset_left

/-- The optimum is preserved even for infeasible tasks, where it is infinity. -/
theorem ValidSlice.optimum_eq (h : I.ValidSlice R K) :
    (I.reachSlice K).optimum = I.optimum := by
  unfold optimum
  apply le_antisymm <;> apply Finset.le_min
  · intro n hn
    obtain ⟨G, hg, rfl⟩ := mem_image.mp hn
    have hp := h.project ((I.mem_solutions _).mp hg)
    apply le_trans (min_le (mem_image_of_mem _ (((I.reachSlice K).mem_solutions _).mpr hp)))
    exact WithTop.coe_le_coe.mpr (sum_le_sum_of_subset inter_subset_left)
  · intro n hn
    obtain ⟨G, hg, rfl⟩ := mem_image.mp hn
    have hf := h.feasible (((I.reachSlice K).mem_solutions _).mp hg)
    exact min_le (mem_image_of_mem I.cost ((I.mem_solutions G).mpr hf))

section Cuts

/-- Add the unneeded part of R to the source side. Exclude vertices outside R. -/
def liftSide (I : DirectedSteiner V E) (R : Finset V) (K : Finset E)
    (X : Finset V) : Finset V :=
  R.filter fun v => v ∈ I.sliceInputs K → v ∈ X

omit [DecidableEq E] in
theorem liftSide_mono (I : DirectedSteiner V E) (R : Finset V) (K : Finset E) :
    Monotone (I.liftSide R K) := by
  intro X Y h v hv
  obtain ⟨hr, hb⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hr, fun hi => h (hb hi)⟩

omit [DecidableEq E] in
private theorem ValidSlice.lift_cut (h : I.ValidSlice R K) {X : Finset V}
    (hs : (I.reachSlice K).sources ⊆ X) (ht : ¬ (I.reachSlice K).targets ⊆ X) :
    I.sources ⊆ I.liftSide R K X ∧ ¬ I.targets ⊆ I.liftSide R K X := by
  constructor
  · intro s hsrc
    exact mem_filter.mpr ⟨h.2.1 hsrc, fun hb => hs (mem_inter.mpr ⟨hsrc, hb⟩)⟩
  · exact fun hall => ht fun _ hv => (mem_filter.mp (hall hv)).2 (mem_union_left _ hv)

omit [DecidableEq E] in
private theorem ValidSlice.crossing (h : I.ValidSlice R K) {X : Finset V}
    {e : E} (he : e ∈ I.edges)
    (hc : I.tail e ⊆ I.liftSide R K X ∧ ¬ I.head e ⊆ I.liftSide R K X) :
    e ∈ K ∧ (I.tail e ⊆ X ∧ ¬ I.head e ⊆ X) := by
  have hR := h.2.2 e he (fun _ hu => (mem_filter.mp (hc.1 hu)).1)
  obtain ⟨v, hv, hn⟩ := Finset.not_subset.mp hc.2
  have hb : v ∈ I.sliceInputs K := by
    by_contra hm
    exact hn (mem_filter.mpr ⟨hR.1 hv, fun hv' => (hm hv').elim⟩)
  have hk := hR.2 _ hv hb
  exact ⟨hk, fun _ hu => (mem_filter.mp (hc.1 hu)).2 (tail_mem_sliceInputs hk hu),
    fun hh => hn (mem_filter.mpr ⟨hR.1 hv, fun _ => hh hv⟩)⟩

variable {x : E → ℕ} {q : ℕ}

/-- Restricting a fractional solution preserves feasibility and cannot cost more. -/
theorem ValidSlice.project_fractional (h : I.ValidSlice R K) (hx : CutFeasible I x q) :
    CutFeasible (I.reachSlice K) x q ∧ fracCost (I.reachSlice K) x ≤ fracCost I x := by
  refine ⟨?_, sum_le_sum_of_subset h.1⟩
  intro X hs ht
  have hc := h.lift_cut hs ht
  have hy := hx _ hc.1 hc.2
  rw [← sum_filter] at hy ⊢
  apply hy.trans
  apply sum_le_sum_of_subset
  intro e he
  obtain ⟨he, hh⟩ := mem_filter.mp he
  exact mem_filter.mpr (h.crossing he hh)

/-- Zero extension of a fractional solution preserves both feasibility and cost. -/
theorem ValidSlice.extend_fractional (h : I.ValidSlice R K)
    (hx : CutFeasible (I.reachSlice K) x q) :
    CutFeasible I (fun e => if e ∈ K then x e else 0) q ∧
    fracCost I (fun e => if e ∈ K then x e else 0) = fracCost (I.reachSlice K) x := by
  constructor
  · intro X hs ht
    apply (hx X (fun _ hu => hs (mem_inter.mp hu).1) ht).trans
    apply le_trans _ (sum_le_sum_of_subset (f := fun e =>
      if I.tail e ⊆ X ∧ ¬ I.head e ⊆ X then (if e ∈ K then x e else 0) else 0) h.1)
    apply sum_le_sum
    intro e he
    change e ∈ K at he
    simp [reachSlice, he]
    exact le_rfl
  · simp [fracCost, mul_ite, inter_eq_right.mpr h.1, reachSlice]

variable {js : Finset J} {X : J → Finset V} {y : J → ℕ} {scale : ℕ}

omit [DecidableEq E] in
/-- A sparse dual certificate on the slice lifts with all its prices unchanged. -/
theorem ValidSlice.lift_packing (h : I.ValidSlice R K)
    (hp : (I.reachSlice K).IsCutPacking js X y scale) :
    I.IsCutPacking js (I.liftSide R K ∘ X) y scale := by
  refine ⟨fun j hj => h.lift_cut (hp.1 j hj).1 (hp.1 j hj).2, ?_⟩
  intro e he
  by_cases hk : e ∈ K
  · apply le_trans _ (hp.2 e hk)
    apply sum_le_sum
    intro j _
    simp only [cutDebit, Function.comp_apply]
    split
    · rename_i hc
      exact (ite_eq_left (h.crossing he hc).2).symm.le
    · exact Nat.zero_le _
  · have hz : ∑ j ∈ js, I.cutDebit (I.liftSide R K ∘ X) y e j = 0 := by
      apply sum_eq_zero
      intro j _
      exact ite_eq_right fun hc => hk (h.crossing he hc).1
    simp [hz]

omit [DecidableEq E] in
theorem ValidSlice.project_packing (h : I.ValidSlice R K)
    (hp : I.IsCutPacking js X y scale) :
    (I.reachSlice K).IsCutPacking js X y scale := by
  exact ⟨fun j hj => ⟨fun _ hs => (hp.1 j hj).1 (mem_inter.mp hs).1, (hp.1 j hj).2⟩,
    fun e he => hp.2 e (h.1 he)⟩

end Cuts

/-- A checked packing and matching selection on the slice certify the full
instance without evaluating its exhaustive solver or its forward closure. -/
theorem ValidSlice.certify (h : I.ValidSlice R K)
    {js : Finset J} {X : J → Finset V} {y : J → ℕ} {scale b : ℕ}
    (hc : (I.reachSlice K).checkPacking js X y scale = some b)
    (hf : (I.reachSlice K).Feasible F) (hw : I.cost F = b) :
    I.Optimal F ∧ I.optimum = ↑b := by
  have ho : I.Optimal F := h.optimal ⟨hf, fun _ hg =>
    hw.le.trans ((I.reachSlice K).checkPacking_sound hc hg)⟩
  exact ⟨ho, (I.optimum_eq_iff b).mpr ⟨F, ho, hw⟩⟩

/-- On feasible instances the chain baseline is invariant too. Both directions
use threshold packings. Lifting preserves inclusion of successive source sides. -/
theorem ValidSlice.chainLowerBound_eq (h : I.ValidSlice R K) (hf : I.Feasible F) :
    (I.reachSlice K).chainLowerBound = I.chainLowerBound := by
  let D := I.reachSlice K
  apply le_antisymm
  · have hp := h.lift_packing D.chainSide_isCutPacking
    have hm : Monotone (I.liftSide R K ∘ D.chainSide) :=
      (I.liftSide_mono R K).comp D.chainSide_mono
    have hn := I.nested_cutPacking_le_chainLowerBound hp (fun i _ j _ =>
      (le_total i j).imp (fun hij => hm hij) (fun hji => hm hji)) hf
    simpa using hn
  · have hp := h.project_packing I.chainSide_isCutPacking
    have hn := D.nested_cutPacking_le_chainLowerBound hp (fun i _ j _ =>
      (le_total i j).imp (fun hij => I.chainSide_mono hij)
        (fun hji => I.chainSide_mono hji)) (h.project hf)
    simpa using hn

/-- A small positive witness for a chain upper bound. Each round can use
any number of enabled edges of cost at most one, including zero-cost edges. -/
def unitLayers (I : DirectedSteiner V E) : ℕ → Finset V
  | 0 => I.sources
  | k + 1 =>
    let prev := I.unitLayers k
    prev ∪ (I.edges.filter fun e => I.weight e ≤ 1 ∧ I.tail e ⊆ prev).biUnion I.head

omit [DecidableEq E] in
theorem chainLowerBound_le_of_unitLayers {k : ℕ} (h : I.targets ⊆ I.unitLayers k) :
    I.chainLowerBound ≤ k := by
  have hb : ∀ n v, v ∈ I.unitLayers n → I.chainPotential v ≤ n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      exact (I.chainIter_sources _ hv).le
    | succ n ih =>
      intro v hv
      rw [unitLayers] at hv
      rcases mem_union.mp hv with hv | hv
      · exact (ih v hv).trans (Nat.le_succ _)
      obtain ⟨e, he, hv⟩ := mem_biUnion.mp hv
      obtain ⟨he, hw, ht⟩ := mem_filter.mp he
      rw [Nat.add_comm]
      exact (I.chainPotential_edge he hv).trans
        (Nat.add_le_add hw (Finset.sup_le fun _ hu => ih _ (ht hu)))
  exact Finset.sup_le fun t ht => hb k t (h ht)

omit [DecidableEq E] in
private theorem unitLayers_succ (I : DirectedSteiner V E) (k : ℕ) :
    I.unitLayers k ⊆ I.unitLayers (k + 1) := by
  rw [unitLayers]
  exact subset_union_left

omit [DecidableEq E] in
/-- Evaluate the chain bound by forward layers on unit-weight graphs. The
strict cap hypothesis excludes unreachable vertices at the initial sentinel. -/
theorem chainLowerBound_le_iff_unitLayers (hw : ∀ e ∈ I.edges, I.weight e = 1)
    {k : ℕ} (hk : k < I.cost I.edges) :
    I.chainLowerBound ≤ k ↔ I.targets ⊆ I.unitLayers k := by
  refine ⟨?_, chainLowerBound_le_of_unitLayers⟩
  have hs : ∀ n, I.sources ⊆ I.unitLayers n := by
    intro n
    induction n with
    | zero => exact Subset.rfl
    | succ n ih => exact ih.trans (I.unitLayers_succ n)
  have hb : ∀ n d v, d < I.cost I.edges → I.chainIter n v ≤ d → v ∈ I.unitLayers d := by
    intro n
    induction n with
    | zero =>
      intro d v hd hv
      rw [chainIter, chainInit] at hv
      split at hv
      · exact hs d (by assumption)
      · exact (hd.not_ge hv).elim
    | succ n ih =>
      intro d v hd hv
      have hmin : I.chainIter (n+1) v ∈ insert (I.chainIter n v)
          ((I.edges.filter fun e => v ∈ I.head e).image fun e =>
            I.weight e + (I.tail e).sup (I.chainIter n)) := by
        rw [chainIter, chainStep]
        exact min'_mem _ _
      rcases mem_insert.mp hmin with hm | hm
      · exact ih d v hd (hm ▸ hv)
      obtain ⟨e, he, heq⟩ := mem_image.mp hm
      obtain ⟨he, hhead⟩ := mem_filter.mp he
      rw [← heq, hw _ he, Nat.add_comm] at hv
      cases d with
      | zero => omega
      | succ d =>
        rw [unitLayers]
        have hsup := Nat.le_of_succ_le_succ hv
        exact mem_union_right _ (mem_biUnion.mpr ⟨e, mem_filter.mpr
          ⟨he, (hw _ he).le, fun u hu => ih d u (by omega) ((le_sup hu).trans hsup)⟩, hhead⟩)
  intro h v hv
  exact hb I.chainSupport.card k v hk ((le_sup hv).trans h)

/-- Exact baseline on the full graph from the first successful unit layer of
the slice. Only the lack of a solution in the preceding layer needs a cap. -/
theorem ValidSlice.chain_eq_of_first_layer (h : I.ValidSlice R K)
    (hf : (I.reachSlice K).Feasible F) (hw : ∀ e ∈ K, I.weight e = 1)
    {k : ℕ} (hk : k < I.cost K)
    (hprev : ¬ I.targets ⊆ (I.reachSlice K).unitLayers k)
    (hnext : I.targets ⊆ (I.reachSlice K).unitLayers (k + 1)) :
    I.chainLowerBound = k + 1 := by
  rw [← h.chainLowerBound_eq (h.feasible hf)]
  refine le_antisymm (chainLowerBound_le_of_unitLayers hnext) ?_
  exact Nat.succ_le_of_lt (lt_of_not_ge fun hc => hprev
    ((chainLowerBound_le_iff_unitLayers (I := I.reachSlice K) hw hk).mp hc))

end LeanLab.DirectedSteiner
