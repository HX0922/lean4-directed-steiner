module

public import LeanLab.Verified.WeightedXor
public import LeanLab.Verified.MandatoryPrice
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# A binary rank lower bound from two greedy completions

Each vertex has one formal coordinate. Free rows express the hyperedge rules.
Subtract the minimum completion price with mandatory facts granted for free
from the original completion price. A final closure test checks
whether the saved purchases actually suffice in the original hypergraph.
-/

@[expose] public section

namespace LeanLab.DirectedSteiner.AutomaticRank

open Finset GreedySpan

variable {d : ℕ} {E : Type*} [LinearOrder E] (I : DirectedSteiner (Fin d) E)

/-! ## Automatically generated equations -/

def unitRow (v : Fin d) : XorVert d := Pi.single v 1

def fresh (e : E) : Finset (Fin d) := I.head e \ (I.sources ∪ I.tail e)

/-- One signal is bought per operation, even when the head has several outputs. -/
def signal (e : E) : XorVert d :=
  if I.weight e = 0 then 0
  else if h : (fresh I e).Nonempty then unitRow ((fresh I e).min' h) else 0

/-- A free rule uses the XOR of its inputs. A paid rule uses its one shared signal. -/
def inputRow (e : E) : XorVert d :=
  if I.weight e = 0 then ∑ v ∈ I.tail e, unitRow v else 0

/-- The equations restrict the binary labels only. They never add reachable
vertices to the original instance. -/
def relations : Finset (XorVert d) :=
  I.sources.image unitRow ∪ I.edges.biUnion fun e =>
    (fresh I e).image fun v => unitRow v - (inputRow I e + signal I e)

def granted : Finset (XorVert d) := relations I ∪ I.requiredFacts.image unitRow

/-! ## Minimum price of completing a span given free rows -/

variable (P : Finset (XorVert d))

def test (F : Finset E) (e : E) : Bool :=
  WeightedXor.covered (P ∪ F.image (signal I)) (signal I e)

def complete : Finset E :=
  buy I.weight (test I P) (I.edges.sort (· ≤ ·))

private noncomputable def known (F : Finset E) : Submodule (ZMod 2) (XorVert d) :=
  space (ZMod 2) id P ⊔ space (ZMod 2) (signal I) F

omit [LinearOrder E] in
private theorem test_iff (F : Finset E) (e : E) :
    test I P F e = true ↔ signal I e ∈ known I P F := by
  rw [test, WeightedXor.covered_iff, space, Finset.sup_union, Finset.sup_image]
  rfl

private noncomputable def projected (e : E) :=
  (space (ZMod 2) id P).mkQ (signal I e)

-- Quotients occur only in the correctness proof. Both actual scans use
-- elimination in the same d-dimensional ambient space.
omit [LinearOrder E] in
private theorem mem_projected (F : Finset E) (e : E) :
    projected I P e ∈ space (ZMod 2) (projected I P) F ↔ signal I e ∈ known I P F := by
  let q := (space (ZMod 2) id P).mkQ
  have hm : space (ZMod 2) (projected I P) F = (space (ZMod 2) (signal I) F).map q := by
    apply le_antisymm
    · exact (space_le _ _).mpr fun a ha => Submodule.mem_map.mpr
        ⟨signal I a, mem_space _ _ ha, rfl⟩
    · apply Submodule.map_le_iff_le_comap.mpr
      exact (space_le _ _).mpr fun a ha => mem_space (ZMod 2) (projected I P) ha
  rw [hm]
  change signal I e ∈ ((space (ZMod 2) (signal I) F).map q).comap q ↔ _
  rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_comm]
  rfl

omit [LinearOrder E] in
private theorem oracle (F : Finset E) (e : E) :
    test I P F e = true ↔ projected I P e ∈ space (ZMod 2) (projected I P) F :=
  (test_iff I P F e).trans (mem_projected I P F e).symm

private theorem complete_spec :
    complete I P ⊆ I.edges ∧ ∀ e ∈ I.edges, signal I e ∈ known I P (complete I P) := by
  obtain ⟨hs, hsp, _⟩ := buy_spec (ZMod 2) (projected I P) I.weight (test I P)
    (oracle I P) (I.edges.sort (· ≤ ·))
  rw [Finset.sort_toFinset] at hs hsp
  refine ⟨hs, fun e he => (mem_projected I P _ e).mp ?_⟩
  rw [complete, hsp]
  exact mem_space _ _ he

private theorem complete_minimal {F : Finset E} (hF : F ⊆ I.edges)
    (hall : ∀ e ∈ I.edges, signal I e ∈ known I P F) :
    I.cost (complete I P) ≤ I.cost F := by
  apply buy_minimal (ZMod 2) (projected I P) I.weight (test I P) (oracle I P)
    (I.edges.sort (· ≤ ·))
  · rwa [Finset.sort_toFinset]
  · rw [Finset.sort_toFinset]
    exact le_antisymm (Finset.sup_mono hF)
      ((space_le _ _).mpr fun e he => (mem_projected I P F e).mpr (hall e he))

private theorem known_insert (F : Finset E) (e : E) :
    known I P (insert e F) = known I P F ⊔ Submodule.span (ZMod 2) {signal I e} := by
  simp only [known, space, Finset.sup_insert, sup_assoc]
  rw [sup_comm (Submodule.span (ZMod 2) {signal I e})]

private theorem known_scan (L : List E) :
    known I P (GreedySpan.scan (test I P) L) = known I P L.toFinset := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [GreedySpan.scan, List.toFinset_cons, known_insert]
    dsimp only
    split
    · rename_i h
      rw [← ih, sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr
        ((test_iff I P _ _).mp h))]
    · rw [known_insert, ih]

-- Both passes use precisely the same order, including ties. Granting more
-- information can only cause the scan to skip additional purchases.
private theorem scan_subset {Q : Finset (XorVert d)} (h : P ⊆ Q) (L : List E) :
    GreedySpan.scan (test I Q) L ⊆ GreedySpan.scan (test I P) L := by
  induction L with
  | nil => exact Subset.rfl
  | cons e L ih =>
    rw [GreedySpan.scan, GreedySpan.scan]
    dsimp only
    by_cases hp : test I P (GreedySpan.scan (test I P) L) e = true
    · have hq : test I Q (GreedySpan.scan (test I Q) L) e = true := by
        rw [test_iff, known_scan] at hp ⊢
        have sub : known I P L.toFinset ≤ known I Q L.toFinset :=
          sup_le_sup (Finset.sup_mono h) le_rfl
        exact sub hp
      rwa [ite_eq_left hq, ite_eq_left hp]
    · rw [ite_eq_right hp]
      split
      · exact ih.trans (subset_insert _ _)
      · exact insert_subset_insert _ ih

theorem complete_antitone {Q : Finset (XorVert d)} (h : P ⊆ Q) :
    complete I Q ⊆ complete I P :=
  scan_subset I P h _

/-! ## The relaxation contains every original execution -/

omit [LinearOrder E] in
private theorem reach_row {F : Finset E} (hF : F ⊆ I.edges) {v : Fin d}
    (hv : I.Reach F v) : unitRow v ∈ known I (relations I) F := by
  let M := known I (relations I) F
  have fixed : ∀ x ∈ relations I, x ∈ M :=
    fun x hx => (show space (ZMod 2) id (relations I) ≤ M from le_sup_left)
      (mem_space (ZMod 2) id hx)
  have src : ∀ v ∈ I.sources, unitRow v ∈ M :=
    fun v hs => fixed _ (mem_union_left _ (mem_image_of_mem _ hs))
  induction hv with
  | source hs => exact src _ hs
  | @fire e v he _ hout ih =>
    by_cases h : v ∈ I.sources ∪ I.tail e
    · exact (mem_union.mp h).elim (src v) (ih v)
    have hrel : unitRow v - (inputRow I e + signal I e) ∈ M := by
      apply fixed
      exact mem_union_right _ (mem_biUnion.mpr ⟨e, hF he,
        mem_image_of_mem _ (mem_sdiff.mpr ⟨hout, h⟩)⟩)
    have hin : inputRow I e ∈ M := by
      unfold inputRow
      split
      · exact M.sum_mem ih
      · exact M.zero_mem
    have hz : signal I e ∈ M :=
      (show space (ZMod 2) (signal I) F ≤ M from le_sup_right) (mem_space _ _ he)
    simpa only [sub_add_cancel] using M.add_mem hrel (M.add_mem hin hz)

private theorem granted_le {F : Finset E} (hf : I.Feasible F) :
    space (ZMod 2) id (granted I) ≤ known I (relations I) F := by
  apply (space_le _ _).mpr
  intro x hx
  rcases mem_union.mp hx with h | h
  · exact (show space (ZMod 2) id (relations I) ≤ known I (relations I) F from le_sup_left)
      (mem_space _ _ h)
  · obtain ⟨v, hv, rfl⟩ := mem_image.mp h
    exact reach_row I hf.1 ((I.mem_closure F).mp (I.requiredFacts_subset hf hv))

/-- The price saved by granting every mandatory fact for free. -/
def bound : ℕ := I.cost (complete I (relations I)) - I.cost (complete I (granted I))

-- A feasible solution followed by the cheaper completion spans every signal.
-- Charging the two sets separately can only overestimate the price of their union.
theorem bound_le_cost {F : Finset E} (hf : I.Feasible F) : bound I ≤ I.cost F := by
  let B := complete I (granted I)
  obtain ⟨hB, hgen⟩ := complete_spec I (granted I)
  have incl : known I (granted I) B ≤ known I (relations I) (F ∪ B) := by
    apply sup_le
    · exact (granted_le I hf).trans
        (sup_le_sup le_rfl (Finset.sup_mono subset_union_left))
    · exact le_sup_of_le_right (Finset.sup_mono subset_union_right)
  have hc : I.cost (complete I (relations I)) ≤ I.cost (F ∪ B) :=
    complete_minimal I _ (union_subset hf.1 hB) fun e he => incl (hgen e he)
  have hu : I.cost (F ∪ B) + I.cost (F ∩ B) = I.cost F + I.cost B := sum_union_inter
  apply Nat.sub_le_iff_le_add.mpr
  exact hc.trans ((Nat.le_add_right _ _).trans hu.le)

/-! ## A checkable sufficient condition for exactness -/

/-- Try the purchases skipped by the second pass, plus all free operations. -/
def candidate : Finset E :=
  (complete I (relations I) \ complete I (granted I)) ∪
    I.edges.filter fun e => I.weight e = 0

theorem candidate_subset : candidate I ⊆ I.edges :=
  union_subset (sdiff_subset.trans (complete_spec I _).1) (filter_subset _ _)

theorem candidate_cost : I.cost (candidate I) = bound I := by
  let A := complete I (relations I)
  let B := complete I (granted I)
  let Z := I.edges.filter fun e => I.weight e = 0
  have sub : B ⊆ A := complete_antitone I _ subset_union_left
  have hprice : I.cost (A \ B) + I.cost B = I.cost A := sum_sdiff sub
  have hz : I.cost Z = 0 := sum_eq_zero fun _ he => (mem_filter.mp he).2
  have hcost : I.cost (A \ B ∪ Z) = I.cost (A \ B) := by
    have hu : I.cost (A \ B ∪ Z) + I.cost ((A \ B) ∩ Z) =
        I.cost (A \ B) + I.cost Z := sum_union_inter
    have hin : I.cost ((A \ B) ∩ Z) = 0 :=
      sum_eq_zero fun _ he => (mem_filter.mp (mem_inter.mp he).2).2
    rwa [hz, hin, Nat.add_zero, Nat.add_zero] at hu
  exact hcost.trans (by change I.cost (A \ B) = I.cost A - I.cost B; omega)

/-- The linear relaxation can discard sequencing constraints. One forward
closure in the actual graph suffices to recognize a matching optimal solution. -/
theorem candidate_optimal_iff :
    I.Optimal (candidate I) ↔ I.targets ⊆ I.closure (candidate I) := by
  rw [← connects_iff_subset_closure]
  constructor
  · exact fun h => h.1.2
  · intro h
    exact ⟨⟨candidate_subset I, h⟩, fun _ hf =>
      (candidate_cost I).le.trans (bound_le_cost I hf)⟩

/-- A negative test is inconclusive. It does not imply infeasibility. -/
def certify : Option (Finset E) :=
  let F := candidate I
  if I.targets ⊆ I.closure F then some F else none

theorem certify_sound {F : Finset E} (h : certify I = some F) :
    I.Optimal F ∧ I.optimum = ↑(bound I) := by
  unfold certify at h
  dsimp only at h
  split at h
  · rename_i hc
    cases Option.some.inj h
    have ho := (candidate_optimal_iff I).mpr hc
    exact ⟨ho, (I.optimum_eq_iff _).mpr ⟨_, ho, candidate_cost I⟩⟩
  · contradiction

/-- The three bounds can share an operation, so take the maximum. Only
the mandatory-price bound adds a chain with an explicitly reduced budget. -/
def combined : ℕ := max I.chainLowerBound (max (MandatoryPrice.bound I) (bound I))

theorem combined_le_cost {F : Finset E} (hf : I.Feasible F) : combined I ≤ I.cost F :=
  max_le (I.chainLowerBound_le_cost hf)
    (max_le (MandatoryPrice.bound_le_cost I hf) (bound_le_cost I hf))

/-- Try the rank candidate first, then keep all tied producers in the
mandatory-price test. Only a positive result asserts an exact optimum. -/
def solve : Option (Finset E) :=
  match certify I with
  | some F => some F
  | none => MandatoryPrice.solve I

theorem solve_sound {F : Finset E} (h : solve I = some F) :
    I.Optimal F ∧ I.cost F = combined I := by
  have hs : I.Optimal F ∧ I.cost F ≤ combined I := by
    unfold solve at h
    split at h
    · rename_i hc
      cases Option.some.inj h
      obtain ⟨ho, hval⟩ := certify_sound I hc
      have heq := ((I.optimal_iff _).mp ho).2.symm.trans hval
      have heq' : I.cost _ = bound I := WithTop.coe_eq_coe.mp heq
      exact ⟨ho, heq'.le.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    · obtain ⟨ho, hval⟩ := MandatoryPrice.solve_sound I h
      have hle : MandatoryPrice.floorCost I ≤ MandatoryPrice.bound I := Nat.le_add_right _ _
      exact ⟨ho, hval.le.trans (hle.trans ((le_max_left _ _).trans (le_max_right _ _)))⟩
  exact ⟨hs.1, le_antisymm hs.2 (combined_le_cost I hs.1.1)⟩

end LeanLab.DirectedSteiner.AutomaticRank
