module

public import LeanLab.Verified.XorCutLP
public import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Acyclic and strictly-positive-weight unbounded separation from full Cut-LP

Unrolls the `𝔽₂^(k+1)` XOR family (`d = k + 1`) across `k + 1` layers `0, 1, …, k`:
- Vertices: `LayeredVert k := Fin (k + 1) × XorVert (k + 1)`.
- Source: `(0, 0)`. Targets: all nonzero vectors at the final layer `(Fin.last k, v)`.
- Paid edges (`weight = M`): `buy v` (`{(0, 0)} → {(0, v)}`) for `v ≠ 0`.
- Auxiliary copy edges (`weight = wAux`): `copy i v` (`{(i.castSucc, v)} → {(i.succ, v)}`).
- Auxiliary XOR edges (`weight = wAux`): `xor i u v` (`{(i.castSucc, u), (i.castSucc, v)} → {(i.succ, u + v)}`).

Every edge strictly increases `topoRank` (hence the hypergraph is acyclic), has
`|head| = 1`, and `|tail| ≤ 2`. Setting `wAux = 1` and `M = layeredAuxCount k + 1` makes
all edge weights strictly positive while retaining `LB_rank = (k + 1) * M ≤ OPT` and
`LP_cut < 3 * M`, proving `OPT / LP_cut > (k + 1) / 3 = Θ(log |V|) → ∞` without cycles
or zero weights.
-/

@[expose] public section

namespace LeanLab.DirectedSteiner

open Finset Module

abbrev LayeredVert (k : ℕ) := Fin (k + 1) × XorVert (k + 1)

/-- Hyperarc identifiers for the `(k + 1)`-layer acyclic `𝔽₂` XOR hypergraph. -/
inductive LayeredEdge (k : ℕ) where
  | buy (v : XorVert (k + 1))
  | copy (i : Fin k) (v : XorVert (k + 1))
  | xor (i : Fin k) (u v : XorVert (k + 1))
  deriving DecidableEq

/-- Strict topological rank witnessing acyclicity of `layeredXor`. -/
def topoRank {k : ℕ} (p : LayeredVert k) : ℕ :=
  2 * p.1.val + if p.2 = 0 then 0 else 1

/-- Auxiliary (copy + XOR) edge set for `layeredXor`. -/
def layeredAuxEdges (k : ℕ) : Finset (LayeredEdge k) :=
  ((Finset.univ : Finset (Fin k × XorVert (k + 1))).image fun p => LayeredEdge.copy p.1 p.2) ∪
    ((Finset.univ : Finset (Fin k × XorVert (k + 1) × XorVert (k + 1))).image
      fun p => LayeredEdge.xor p.1 p.2.1 p.2.2)

/-- Number of auxiliary (copy + XOR) edges in `layeredXor k M wAux`. -/
def layeredAuxCount (k : ℕ) : ℕ := (layeredAuxEdges k).card

/-- Layered acyclic `(k + 1)`-dimensional `𝔽₂` XOR hypergraph with paid weight `M` and
auxiliary copy/XOR weight `wAux`. -/
def layeredXor (k M wAux : ℕ) : DirectedSteiner (LayeredVert k) (LayeredEdge k) where
  edges :=
    (Finset.univ.erase (0 : XorVert (k + 1))).image LayeredEdge.buy ∪ layeredAuxEdges k
  tail
    | .buy _ => {(0, 0)}
    | .copy i v => {(i.castSucc, v)}
    | .xor i u v => {(i.castSucc, u), (i.castSucc, v)}
  head
    | .buy v => {(0, v)}
    | .copy i v => {(i.succ, v)}
    | .xor i u v => {(i.succ, u + v)}
  weight
    | .buy _ => M
    | .copy _ _ => wAux
    | .xor _ _ _ => wAux
  sources := {(0, 0)}
  targets := (Finset.univ.erase (0 : XorVert (k + 1))).image (fun v => (Fin.last k, v))

/-! ## Structural properties: acyclicity, single-head, `|tail| ≤ 2`, positive weights -/

theorem layeredXor_acyclic (k M wAux : ℕ) {e : LayeredEdge k}
    (he : e ∈ (layeredXor k M wAux).edges)
    {u v : LayeredVert k} (hu : u ∈ (layeredXor k M wAux).tail e)
    (hv : v ∈ (layeredXor k M wAux).head e) :
    topoRank u < topoRank v := by
  rcases e with x | ⟨i, x⟩ | ⟨i, x, y⟩
  · have hx : x ≠ 0 := by
      simpa [layeredXor, layeredAuxEdges] using he
    simp only [layeredXor, Finset.mem_singleton] at hu hv
    subst u
    subst v
    simp [topoRank, hx]
  · simp only [layeredXor, Finset.mem_singleton] at hu hv
    subst u
    subst v
    simp only [topoRank, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  · simp only [layeredXor, Finset.mem_insert, Finset.mem_singleton] at hu
    simp only [layeredXor, Finset.mem_singleton] at hv
    subst v
    rcases hu with rfl | rfl
    · simp only [topoRank, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
    · simp only [topoRank, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega

theorem layeredXor_single_head (k M wAux : ℕ) {e : LayeredEdge k}
    (he : e ∈ (layeredXor k M wAux).edges) :
    ((layeredXor k M wAux).head e).card = 1 := by
  rcases e with x | ⟨i, x⟩ | ⟨i, x, y⟩ <;> simp [layeredXor]

theorem layeredXor_tail_le_two (k M wAux : ℕ) {e : LayeredEdge k}
    (he : e ∈ (layeredXor k M wAux).edges) :
    ((layeredXor k M wAux).tail e).card ≤ 2 := by
  rcases e with x | ⟨i, x⟩ | ⟨i, x, y⟩
  · simp [layeredXor]
  · simp [layeredXor]
  · simp [layeredXor]
    exact Finset.card_le_two

theorem layeredXor_pos_weights (k M wAux : ℕ) (hM : 0 < M) (hw : 0 < wAux)
    {e : LayeredEdge k} (he : e ∈ (layeredXor k M wAux).edges) :
    0 < (layeredXor k M wAux).weight e := by
  rcases e with x | ⟨i, x⟩ | ⟨i, x, y⟩ <;> simp [layeredXor, hM, hw]

/-! ## Linear rank lower bound and feasibility -/

/-- Layer-invariant linear subspace label `U (i, v) = span {v}`. -/
noncomputable def layeredLabel (k : ℕ) (p : LayeredVert k) :
    Submodule (ZMod 2) (XorVert (k + 1)) :=
  xorLabel (k + 1) p.2

private theorem layered_xorLabel_zero (d : ℕ) : xorLabel d 0 = ⊥ :=
  Submodule.span_zero_singleton _

private theorem xorLabel_add_le {d : ℕ} (u v : XorVert d) :
    xorLabel d (u + v) ≤ xorLabel d u ⊔ xorLabel d v :=
  (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.add_mem_sup
    (Submodule.mem_span_singleton_self _) (Submodule.mem_span_singleton_self _))

private theorem layered_obsRank_targets (k M wAux : ℕ) :
    obsRank (layeredLabel k) ((layeredXor k M wAux).sources ∪ (layeredXor k M wAux).targets) -
      obsRank (layeredLabel k) (layeredXor k M wAux).sources = k + 1 := by
  have hs : ((layeredXor k M wAux).sources).sup (layeredLabel k) = ⊥ := by
    rw [show (layeredXor k M wAux).sources = {(0, 0)} from rfl, sup_singleton]
    exact layered_xorLabel_zero (k + 1)
  have ht : (((layeredXor k M wAux).sources ∪ (layeredXor k M wAux).targets)).sup
      (layeredLabel k) = ⊤ := by
    apply top_unique
    intro v _
    by_cases hv : v = 0
    · subst hv
      exact Submodule.zero_mem _
    · have hmem : (Fin.last k, v) ∈
          (layeredXor k M wAux).sources ∪ (layeredXor k M wAux).targets := by
        simp [layeredXor, hv]
      exact (Finset.le_sup (f := layeredLabel k) hmem) (Submodule.mem_span_singleton_self v)
  unfold obsRank spaceDim
  rw [hs, ht, finrank_bot, finrank_top, Nat.sub_zero]
  exact (Module.finrank_pi (ZMod 2)).trans (Fintype.card_fin (k + 1))

private theorem layered_rankCharge_buy (k M wAux : ℕ) {x : XorVert (k + 1)}
    (hx : x ≠ 0) :
    (layeredXor k M wAux).rankCharge (layeredLabel k) (LayeredEdge.buy x) = 1 := by
  have hs : (((layeredXor k M wAux).sources ∪
      (layeredXor k M wAux).tail (LayeredEdge.buy x))).sup (layeredLabel k) = ⊥ := by
    simp [layeredXor, layeredLabel, layered_xorLabel_zero]
  have hst : (((layeredXor k M wAux).sources ∪
      (layeredXor k M wAux).tail (LayeredEdge.buy x) ∪
      (layeredXor k M wAux).head (LayeredEdge.buy x))).sup (layeredLabel k) =
      xorLabel (k + 1) x := by
    simp [layeredXor, layeredLabel, layered_xorLabel_zero]
  unfold rankCharge obsRank spaceDim
  rw [hs, hst, finrank_bot, xorLabel, finrank_span_singleton hx]

private theorem layered_rankCharge_copy (k M wAux : ℕ) (i : Fin k) (x : XorVert (k + 1)) :
    (layeredXor k M wAux).rankCharge (layeredLabel k) (LayeredEdge.copy i x) = 0 := by
  have h1 : (((layeredXor k M wAux).sources ∪
      (layeredXor k M wAux).tail (LayeredEdge.copy i x))).sup (layeredLabel k) =
      xorLabel (k + 1) x := by
    simp [layeredXor, layeredLabel, layered_xorLabel_zero]
  have h2 : (((layeredXor k M wAux).sources ∪
      (layeredXor k M wAux).tail (LayeredEdge.copy i x) ∪
      (layeredXor k M wAux).head (LayeredEdge.copy i x))).sup (layeredLabel k) =
      xorLabel (k + 1) x := by
    rw [sup_union, h1]
    have hh : ((layeredXor k M wAux).head (LayeredEdge.copy i x)).sup (layeredLabel k) =
        xorLabel (k + 1) x := by
      simp [layeredXor, layeredLabel]
    rw [hh, sup_idem]
  unfold rankCharge obsRank spaceDim
  rw [h1, h2, Nat.sub_self]

private theorem layered_rankCharge_xor (k M wAux : ℕ) (i : Fin k) (u v : XorVert (k + 1)) :
    (layeredXor k M wAux).rankCharge (layeredLabel k) (LayeredEdge.xor i u v) = 0 := by
  have h1 : (((layeredXor k M wAux).sources ∪
      (layeredXor k M wAux).tail (LayeredEdge.xor i u v))).sup (layeredLabel k) =
      xorLabel (k + 1) u ⊔ xorLabel (k + 1) v := by
    simp [layeredXor, layeredLabel, layered_xorLabel_zero]
  have h2 : (((layeredXor k M wAux).sources ∪
      (layeredXor k M wAux).tail (LayeredEdge.xor i u v) ∪
      (layeredXor k M wAux).head (LayeredEdge.xor i u v))).sup (layeredLabel k) =
      xorLabel (k + 1) u ⊔ xorLabel (k + 1) v := by
    rw [sup_union, h1]
    have hh : ((layeredXor k M wAux).head (LayeredEdge.xor i u v)).sup (layeredLabel k) =
        xorLabel (k + 1) (u + v) := by
      simp [layeredXor, layeredLabel]
    rw [hh]
    exact sup_eq_left.mpr (xorLabel_add_le u v)
  unfold rankCharge obsRank spaceDim
  rw [h1, h2, Nat.sub_self]

/-- Linear rank lower bound: every feasible solution costs at least `(k + 1) * M`. -/
theorem layeredXor_rank_lower (k M wAux : ℕ) {F : Finset (LayeredEdge k)}
    (hf : (layeredXor k M wAux).Feasible F) :
    (k + 1) * M ≤ (layeredXor k M wAux).cost F := by
  have hobs := layered_obsRank_targets k M wAux
  have hlocal : ∀ e ∈ (layeredXor k M wAux).edges,
      M * (layeredXor k M wAux).rankCharge (layeredLabel k) e ≤
        1 * (layeredXor k M wAux).weight e := by
    intro e he
    rcases e with x | ⟨i, x⟩ | ⟨i, x, y⟩
    · have hx : x ≠ 0 := by simpa [layeredXor, layeredAuxEdges] using he
      rw [layered_rankCharge_buy k M wAux hx]
      simp [layeredXor]
    · rw [layered_rankCharge_copy k M wAux i x]
      simp [layeredXor]
    · rw [layered_rankCharge_xor k M wAux i x y]
      simp [layeredXor]
  have h := (layeredXor k M wAux).rank_bound (layeredLabel k) M 1 hlocal hf
  rw [hobs, one_mul] at h
  simpa only [Nat.mul_comm] using h

/-- Standard basis vector in `𝔽₂^d`. -/
private def basisVec (d : ℕ) (j : Fin d) : XorVert d :=
  Pi.single j (1 : ZMod 2)

private theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private theorem basisVec_ne_zero (d : ℕ) (j : Fin d) : basisVec d j ≠ 0 := by
  intro h
  have hcoord : basisVec d j j = 1 := by
    simp [basisVec, Pi.single_eq_same]
  have hz := congrFun h j
  rw [hcoord] at hz
  exact (by decide : (1 : ZMod 2) ≠ 0) hz

/-- Hamming weight (support size) of a binary vector. -/
private def hamWeight (d : ℕ) (v : XorVert d) : ℕ :=
  (Finset.univ.filter fun j => v j ≠ 0).card

private theorem hamWeight_le (d : ℕ) (v : XorVert d) : hamWeight d v ≤ d := by
  unfold hamWeight
  exact (Finset.card_filter_le Finset.univ (fun j : Fin d => v j ≠ 0)).trans (by simp)

private theorem hamWeight_eq_zero_iff (d : ℕ) (v : XorVert d) :
    hamWeight d v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    by_contra hi
    have hmem : i ∈ Finset.univ.filter (fun j => v j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hpos : 0 < hamWeight d v := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  · rintro rfl
    simp [hamWeight]

private theorem hamWeight_single {d : ℕ} (j : Fin d) :
    hamWeight d (basisVec d j) = 1 := by
  unfold hamWeight
  have hset : (Finset.univ : Finset (Fin d)).filter
      (fun i => basisVec d j i ≠ 0) = {j} := by
    ext i
    by_cases hij : i = j
    · subst hij
      simp [basisVec]
    · simp [basisVec, hij]
  rw [hset]
  simp

private theorem eq_pi_single_of_hamWeight_eq_one {d : ℕ} {v : XorVert d}
    (hv : hamWeight d v = 1) : ∃ j, v = basisVec d j := by
  unfold hamWeight at hv
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hv
  refine ⟨j, ?_⟩
  funext i
  rw [basisVec, Pi.single_apply]
  by_cases hij : i = j
  · subst hij
    have hmem : i ∈ Finset.univ.filter (fun j => v j ≠ 0) := by
      rw [hj]
      simp
    have hne : v i ≠ 0 := (Finset.mem_filter.mp hmem).2
    have h1 := (xor_scalar_cases (v i)).resolve_left hne
    simp [h1]
  · have hnot : i ∉ Finset.univ.filter (fun j => v j ≠ 0) := by
      rw [hj]
      simp [hij]
    have hzero : v i = 0 := by
      by_contra h
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [hij, hzero]

private theorem single_one_add_self {d : ℕ} (j : Fin d) :
    (basisVec d j + basisVec d j : XorVert d) = 0 := by
  funext i
  change basisVec d j i + basisVec d j i = (0 : ZMod 2)
  by_cases hij : i = j
  · subst hij
    have h1 : basisVec d i i = 1 := by
      simp [basisVec, Pi.single_eq_same]
    rw [h1, zmod2_one_add_one]
  · have h0 : basisVec d j i = 0 := by
      unfold basisVec
      exact Pi.single_eq_of_ne (M := fun _ => ZMod 2) hij (1 : ZMod 2)
    rw [h0, add_zero]

private theorem hamWeight_add_single {d : ℕ} {v : XorVert d} {j : Fin d}
    (hj : v j ≠ 0) :
    hamWeight d (v + basisVec d j) = hamWeight d v - 1 := by
  have hvj : v j = 1 := (xor_scalar_cases (v j)).resolve_left hj
  have hset : (Finset.univ : Finset (Fin d)).filter
      (fun i => (v + basisVec d j) i ≠ 0) =
      ((Finset.univ : Finset (Fin d)).filter (fun i => v i ≠ 0)).erase j := by
    ext i
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
    by_cases hij : i = j
    · subst hij
      have hsum : (v + basisVec d i) i = 0 := by
        have h1 : basisVec d i i = 1 := by
          simp [basisVec, Pi.single_eq_same]
        rw [Pi.add_apply, h1, hvj, zmod2_one_add_one]
      simp [hsum]
    · have h0 : basisVec d j i = 0 := by
        unfold basisVec
        exact Pi.single_eq_of_ne (M := fun _ => ZMod 2) hij (1 : ZMod 2)
      have hvi : (v + basisVec d j) i = v i := by
        rw [Pi.add_apply, h0, add_zero]
      rw [hvi]
      simp [hij]
  unfold hamWeight
  rw [hset]
  have hmem : j ∈ (Finset.univ : Finset (Fin d)).filter (fun i => v i ≠ 0) := by
    simp [hj]
  rw [Finset.card_erase_of_mem hmem]

private def layeredBasisEdges (k : ℕ) : Finset (LayeredEdge k) :=
  ((Finset.univ : Finset (Fin (k + 1))).image
    fun j => LayeredEdge.buy (basisVec (k + 1) j)) ∪ layeredAuxEdges k

private theorem layered_reach_weight_le (k M wAux : ℕ) :
    ∀ (n : ℕ) (hn : n ≤ k) (v : XorVert (k + 1)),
      hamWeight (k + 1) v ≤ n + 1 →
        (layeredXor k M wAux).Reach (layeredBasisEdges k)
          (⟨n, Nat.lt_succ_of_le hn⟩, v) := by
  intro n
  induction n with
  | zero =>
    intro hn v hv
    by_cases hv0 : v = 0
    · subst v
      exact Reach.source (by simp [layeredXor])
    · have hw1 : hamWeight (k + 1) v = 1 := by
        have hne : hamWeight (k + 1) v ≠ 0 := by
          intro h
          exact hv0 ((hamWeight_eq_zero_iff (k + 1) v).mp h)
        omega
      obtain ⟨j, rfl⟩ := eq_pi_single_of_hamWeight_eq_one hw1
      apply Reach.fire (e := LayeredEdge.buy (basisVec (k + 1) j))
      · exact mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      · intro u hu
        simp only [layeredXor, Finset.mem_singleton] at hu
        subst u
        exact Reach.source (by simp [layeredXor])
      · simp [layeredXor]
  | succ n ih =>
    intro hn v hv
    let i : Fin k := ⟨n, by omega⟩
    change (layeredXor k M wAux).Reach (layeredBasisEdges k) (i.succ, v)
    by_cases hle : hamWeight (k + 1) v ≤ n + 1
    · have hreach : (layeredXor k M wAux).Reach (layeredBasisEdges k) (i.castSucc, v) :=
        ih (by omega) v hle
      apply Reach.fire (e := LayeredEdge.copy i v)
      · exact mem_union_right _ (mem_union_left _
          (Finset.mem_image.mpr ⟨(i, v), Finset.mem_univ _, rfl⟩))
      · intro u hu
        simp only [layeredXor, Finset.mem_singleton] at hu
        subst u
        exact hreach
      · simp [layeredXor]
    · have hwv : hamWeight (k + 1) v = n + 2 := by omega
      have hle2 : n + 2 ≤ hamWeight (k + 1) v := by omega
      obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
        by_contra h
        push Not at h
        have hv0 : v = 0 := funext h
        subst hv0
        simp [hamWeight] at hle2
      let e : XorVert (k + 1) := basisVec (k + 1) j
      let w : XorVert (k + 1) := v + e
      have hw : hamWeight (k + 1) w = n + 1 := by
        have h := hamWeight_add_single (d := k + 1) (v := v) (j := j) hj
        change hamWeight (k + 1) (v + basisVec (k + 1) j) = n + 1
        rw [h, hwv]
        omega
      have he : hamWeight (k + 1) e = 1 := by
        change hamWeight (k + 1) (basisVec (k + 1) j) = 1
        exact hamWeight_single j
      have hreach_w : (layeredXor k M wAux).Reach (layeredBasisEdges k) (i.castSucc, w) :=
        ih (by omega) w (by omega)
      have hreach_e : (layeredXor k M wAux).Reach (layeredBasisEdges k) (i.castSucc, e) :=
        ih (by omega) e (by omega)
      have hsum : w + e = v := by
        simp [w, e, add_assoc, single_one_add_self]
      rw [← hsum]
      apply Reach.fire (e := LayeredEdge.xor i w e)
      · exact mem_union_right _ (mem_union_right _
          (Finset.mem_image.mpr ⟨(i, (w, e)), Finset.mem_univ _, rfl⟩))
      · intro u hu
        simp only [layeredXor, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact hreach_w
        · exact hreach_e
      · simp [layeredXor]

/-- Feasibility witness: buying the `k + 1` standard basis vectors at layer 0 plus all
auxiliary copy/XOR edges reaches every target at the final layer. -/
theorem layeredXor_exists_feasible (k M wAux : ℕ) :
    ∃ F : Finset (LayeredEdge k), (layeredXor k M wAux).Feasible F := by
  refine ⟨layeredBasisEdges k, ?_, ?_⟩
  · intro e he
    rcases mem_union.mp he with h | h
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      refine mem_union_left _ (Finset.mem_image.mpr ⟨basisVec (k + 1) j, ?_, rfl⟩)
      simp [basisVec_ne_zero]
    · exact mem_union_right _ h
  · intro t ht
    simp only [layeredXor] at ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
    have hreach := layered_reach_weight_le k M wAux k le_rfl v (hamWeight_le (k + 1) v)
    have hlast : (⟨k, Nat.lt_succ_of_le le_rfl⟩ : Fin (k + 1)) = Fin.last k := by
      ext
      rfl
    simpa [hlast] using hreach

/-! ## Fractional Cut-LP upper bound and strictly-positive acyclic separation -/

/-- Fractional solution `x(paid) = 1 / 2^k`, `x(aux) = 1` (scaled by `q = 2^k`). -/
def layeredXorFracSol (k : ℕ) : LayeredEdge k → ℕ
  | .buy _ => 1
  | .copy _ _ => 2 ^ k
  | .xor _ _ _ => 2 ^ k

theorem layeredXorFracSol_le (k : ℕ) (e : LayeredEdge k) :
    layeredXorFracSol k e ≤ 2 ^ k := by
  rcases e with x | ⟨i, x⟩ | ⟨i, x, y⟩
  · simp only [layeredXorFracSol]
    exact Nat.one_le_pow _ _ (by decide)
  · simp [layeredXorFracSol]
  · simp [layeredXorFracSol]

private theorem layered_edges_sum (k M wAux : ℕ) (f : LayeredEdge k → ℕ) :
    ∑ e ∈ (layeredXor k M wAux).edges, f e =
      (∑ v ∈ Finset.univ.erase (0 : XorVert (k + 1)), f (LayeredEdge.buy v)) +
        ∑ e ∈ layeredAuxEdges k, f e := by
  change ∑ e ∈ ((Finset.univ.erase (0 : XorVert (k + 1))).image LayeredEdge.buy ∪
    layeredAuxEdges k), f e = _
  rw [Finset.sum_union]
  · rw [Finset.sum_image]
    intro a _ b _ h
    exact LayeredEdge.buy.inj h
  · rw [Finset.disjoint_left]
    intro e he haux
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    simp [layeredAuxEdges] at haux

private theorem layered_vert_card (d : ℕ) : Fintype.card (XorVert d) = 2 ^ d := by
  simp [XorVert]

/-- `layeredXorFracSol k / 2^k` satisfies every directed B-cut of `layeredXor k M wAux`. -/
theorem layeredXor_cutLP_feasible (k M wAux : ℕ) :
    CutFeasible (layeredXor k M wAux) (layeredXorFracSol k) (2 ^ k) := by
  intro X hs ht
  classical
  have hsrc : ((0 : Fin (k + 1)), (0 : XorVert (k + 1))) ∈ X := by
    apply hs
    simp [layeredXor]
  let Y : Fin (k + 1) → Finset (XorVert (k + 1)) :=
    fun i => Finset.univ.filter fun v => (i, v) ∈ X
  have hmemY : ∀ (i : Fin (k + 1)) (v : XorVert (k + 1)), v ∈ Y i ↔ (i, v) ∈ X := by
    intro i v
    simp [Y]
  let Y0 : Finset (XorVert (k + 1)) := Y 0
  by_cases haux : ∃ e ∈ layeredAuxEdges k,
      (layeredXor k M wAux).tail e ⊆ X ∧ ¬ (layeredXor k M wAux).head e ⊆ X
  · obtain ⟨e, heaux, htail, hhead⟩ := haux
    have he : e ∈ (layeredXor k M wAux).edges := mem_union_right _ heaux
    have hx : layeredXorFracSol k e = 2 ^ k := by
      rcases e with x | ⟨i, x⟩ | ⟨i, x, y⟩
      · simp [layeredAuxEdges] at heaux
      · simp [layeredXorFracSol]
      · simp [layeredXorFracSol]
    have hterm :
        (if (layeredXor k M wAux).tail e ⊆ X ∧ ¬ (layeredXor k M wAux).head e ⊆ X
          then layeredXorFracSol k e else 0) = 2 ^ k := by
      rw [ite_eq_left ⟨htail, hhead⟩, hx]
    calc
      2 ^ k = _ := hterm.symm
      _ ≤ ∑ e' ∈ (layeredXor k M wAux).edges,
            if (layeredXor k M wAux).tail e' ⊆ X ∧
                ¬ (layeredXor k M wAux).head e' ⊆ X
              then layeredXorFracSol k e' else 0 :=
        Finset.single_le_sum
          (f := fun e' => if (layeredXor k M wAux).tail e' ⊆ X ∧
              ¬ (layeredXor k M wAux).head e' ⊆ X
            then layeredXorFracSol k e' else 0)
          (fun e' _ => Nat.zero_le _) he
  · have hclose : ∀ e ∈ layeredAuxEdges k,
        (layeredXor k M wAux).tail e ⊆ X → (layeredXor k M wAux).head e ⊆ X := by
      intro e he htail
      by_contra hhead
      exact haux ⟨e, he, htail, hhead⟩
    have hcopy : ∀ (i : Fin k) (v : XorVert (k + 1)),
        (i.castSucc, v) ∈ X → (i.succ, v) ∈ X := by
      intro i v hv
      have he : LayeredEdge.copy i v ∈ layeredAuxEdges k :=
        mem_union_left _ (Finset.mem_image.mpr ⟨(i, v), Finset.mem_univ _, rfl⟩)
      have htail : (layeredXor k M wAux).tail (LayeredEdge.copy i v) ⊆ X := by
        intro z hz
        simp only [layeredXor, Finset.mem_singleton] at hz
        subst z
        exact hv
      have hhead := hclose _ he htail
      simpa [layeredXor] using hhead
    have hxor : ∀ (i : Fin k) (u v : XorVert (k + 1)),
        (i.castSucc, u) ∈ X → (i.castSucc, v) ∈ X → (i.succ, u + v) ∈ X := by
      intro i u v hu hv
      have he : LayeredEdge.xor i u v ∈ layeredAuxEdges k :=
        mem_union_right _ (Finset.mem_image.mpr ⟨(i, (u, v)), Finset.mem_univ _, rfl⟩)
      have htail : (layeredXor k M wAux).tail (LayeredEdge.xor i u v) ⊆ X := by
        intro z hz
        simp only [layeredXor, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hu
        · exact hv
      have hhead := hclose _ he htail
      simpa [layeredXor] using hhead
    have hspan_step : ∀ (n : ℕ) (hn : n ≤ k) (S : Finset (XorVert (k + 1))),
        S ⊆ Y 0 → S.card ≤ n + 1 →
          (∑ v ∈ S, v) ∈ Y ⟨n, Nat.lt_succ_of_le hn⟩ := by
      intro n
      induction n with
      | zero =>
        intro hn S hS hcard
        have h0fin : (⟨0, Nat.lt_succ_of_le hn⟩ : Fin (k + 1)) = 0 := by
          ext
          rfl
        rw [h0fin]
        rw [hmemY 0 (∑ v ∈ S, v)]
        by_cases hS0 : S = ∅
        · subst S
          simpa using hsrc
        · have hcard1 : S.card = 1 := by
            have hpos : 0 < S.card :=
              Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hS0)
            omega
          obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
          simpa using (hmemY 0 a).mp (hS (Finset.mem_singleton_self a))
      | succ n ih =>
        intro hn S hS hcard
        let i : Fin k := ⟨n, by omega⟩
        change (∑ v ∈ S, v) ∈ Y i.succ
        by_cases hle : S.card ≤ n + 1
        · have hrec := ih (by omega) S hS hle
          have hmem : (i.castSucc, ∑ v ∈ S, v) ∈ X := by
            apply (hmemY i.castSucc _).mp
            exact hrec
          have hnext := hcopy i (∑ v ∈ S, v) hmem
          exact (hmemY i.succ _).mpr hnext
        · have hcardeq : S.card = n + 2 := by omega
          have hnonempty : S.Nonempty := by
            rw [← Finset.ne_empty_iff_nonempty]
            intro hS0
            subst S
            simp at hcardeq
          obtain ⟨a, ha⟩ := hnonempty
          let S' : Finset (XorVert (k + 1)) := S.erase a
          have hS'card : S'.card = n + 1 := by
            change (S.erase a).card = n + 1
            rw [Finset.card_erase_of_mem ha, hcardeq]
            omega
          have hS'sub : S' ⊆ Y 0 := fun v hv => hS (Finset.mem_of_mem_erase hv)
          have hrecS' := ih (by omega) S' hS'sub (by omega)
          have hrecA := ih (by omega) ({a} : Finset (XorVert (k + 1)))
            (by
              intro v hv
              rw [Finset.mem_singleton] at hv
              subst v
              exact hS ha)
            (by
              rw [Finset.card_singleton]
              omega)
          have hsumS'_X : (i.castSucc, ∑ v ∈ S', v) ∈ X := by
            apply (hmemY i.castSucc _).mp
            exact hrecS'
          have haY : a ∈ Y i.castSucc := by
            have h : (∑ v ∈ ({a} : Finset (XorVert (k + 1))), v) ∈ Y i.castSucc := hrecA
            simpa using h
          have haX : (i.castSucc, a) ∈ X := by
            exact (hmemY i.castSucc a).mp haY
          have hnext := hxor i (∑ v ∈ S', v) a hsumS'_X haX
          have hsum_eq : (∑ v ∈ S', v) + a = ∑ v ∈ S, v := by
            change (∑ v ∈ S.erase a, v) + a = ∑ v ∈ S, v
            exact Finset.sum_erase_add S (fun v => v) ha
          have hfinal : (i.succ, ∑ v ∈ S, v) ∈ X := by
            rw [← hsum_eq]
            exact hnext
          exact (hmemY i.succ _).mpr hfinal
    let M0 : Submodule (ZMod 2) (XorVert (k + 1)) :=
      Submodule.span (ZMod 2) (Y0 : Set (XorVert (k + 1)))
    have hY0_mem_M0 : ∀ v ∈ Y0, v ∈ M0 := fun v hv => Submodule.subset_span hv
    by_cases htop : M0 = ⊤
    · obtain ⟨b, hb_sub, hb_span, hb_li⟩ :=
        exists_linearIndependent (ZMod 2) (Y0 : Set (XorVert (k + 1)))
      let B : Finset (XorVert (k + 1)) := b.toFinset
      have hB_coe : (B : Set (XorVert (k + 1))) = b := Set.coe_toFinset b
      have hB_sub : B ⊆ Y0 := by
        intro v hv
        have hvb : v ∈ b := by
          rw [← hB_coe]
          exact hv
        exact hb_sub hvb
      have hB_span : Submodule.span (ZMod 2) (B : Set (XorVert (k + 1))) = ⊤ := by
        rw [hB_coe]
        exact hb_span.trans htop
      have hB_card : B.card ≤ k + 1 := by
        have hcardb : Fintype.card b ≤ k + 1 := by
          have hfr : finrank (ZMod 2) (XorVert (k + 1)) = k + 1 :=
            (Module.finrank_pi (ZMod 2)).trans (Fintype.card_fin (k + 1))
          simpa [hfr] using hb_li.fintype_card_le_finrank
        have hsetcard : B.card = Fintype.card b := by
          change b.toFinset.card = Fintype.card b
          exact Set.toFinset_card b
        omega
      have hmem_target : ∀ v : XorVert (k + 1), (Fin.last k, v) ∈ X := by
        intro v
        have hv_span : v ∈ Submodule.span (ZMod 2) (B : Set (XorVert (k + 1))) := by
          rw [hB_span]
          trivial
        rw [Submodule.mem_span_finset] at hv_span
        obtain ⟨f, hf_supp, hf_sum⟩ := hv_span
        let S : Finset (XorVert (k + 1)) := B.filter fun a => f a ≠ 0
        have hS_eq_sum : (∑ a ∈ S, a) = v := by
          have h1 : (∑ a ∈ B, f a • a) =
              ∑ a ∈ B, if f a ≠ 0 then a else 0 := by
            apply Finset.sum_congr rfl
            intro a _
            by_cases ha : f a = 0
            · simp [ha]
            · have ha1 : f a = 1 := (xor_scalar_cases (f a)).resolve_left ha
              simp [ha1]
          have h2 : (∑ a ∈ S, a) = ∑ a ∈ B, if f a ≠ 0 then a else 0 := by
            dsimp [S]
            rw [Finset.sum_filter]
          calc
            ∑ a ∈ S, a = ∑ a ∈ B, if f a ≠ 0 then a else 0 := h2
            _ = ∑ a ∈ B, f a • a := h1.symm
            _ = v := hf_sum
        have hS_sub_B : S ⊆ B := by
          intro a ha
          exact (Finset.mem_filter.mp ha).1
        have hS_sub_Y0 : S ⊆ Y 0 := fun a ha => hB_sub (hS_sub_B ha)
        have hS_card : S.card ≤ k + 1 :=
          (Finset.card_le_card hS_sub_B).trans hB_card
        have hmemSk := hspan_step k le_rfl S hS_sub_Y0 hS_card
        have hvYk : v ∈ Y (Fin.last k) := by
          rw [← hS_eq_sum]
          exact hmemSk
        exact (hmemY (Fin.last k) v).mp hvYk
      have htargets : (layeredXor k M wAux).targets ⊆ X := by
        intro t htmem
        simp only [layeredXor] at htmem
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp htmem
        exact hmem_target v
      exfalso
      exact absurd htargets ht
    · have hproper : M0 ≠ ⊤ := htop
      have hcardM := card_le_half_of_proper_subspace (d := k + 1) (by omega) M0 hproper
      have hYcardM : Y0.card ≤ Nat.card M0 := by
        have hsub : (Y0 : Set (XorVert (k + 1))) ⊆ (M0 : Set (XorVert (k + 1))) :=
          fun v hv => hY0_mem_M0 v hv
        have h1 : (Y0 : Set (XorVert (k + 1))).ncard ≤
            (M0 : Set (XorVert (k + 1))).ncard := Set.ncard_le_ncard hsub
        rw [Set.ncard_coe_finset] at h1
        rw [← Nat.card_coe_set_eq] at h1
        exact h1
      have hYcard : Y0.card ≤ 2 ^ k := by
        have h2 : Nat.card M0 ≤ 2 ^ k := by simpa using hcardM
        exact hYcardM.trans h2
      let f : LayeredEdge k → ℕ := fun e =>
        if (layeredXor k M wAux).tail e ⊆ X ∧
            ¬ (layeredXor k M wAux).head e ⊆ X
          then layeredXorFracSol k e else 0
      let Bnon : Finset (XorVert (k + 1)) := Finset.univ.erase 0
      have haux_zero : ∀ e ∈ layeredAuxEdges k, f e = 0 := by
        intro e he
        change (if (layeredXor k M wAux).tail e ⊆ X ∧
            ¬ (layeredXor k M wAux).head e ⊆ X
          then layeredXorFracSol k e else 0) = 0
        rw [ite_eq_right (by intro hconj; exact haux ⟨e, he, hconj⟩)]
      have hbuy_term : ∀ v ∈ Bnon, f (LayeredEdge.buy v) =
          if v ∉ Y0 then 1 else 0 := by
        intro v hv
        have htail : (layeredXor k M wAux).tail (LayeredEdge.buy v) ⊆ X := by
          intro z hz
          simp only [layeredXor, Finset.mem_singleton] at hz
          subst z
          exact hsrc
        have hhead_iff : (layeredXor k M wAux).head (LayeredEdge.buy v) ⊆ X ↔ v ∈ Y0 := by
          constructor
          · intro h
            have hmem : ((0 : Fin (k + 1)), v) ∈ X := by
              apply h
              simp [layeredXor]
            exact (hmemY 0 v).mpr hmem
          · intro hvY z hz
            simp only [layeredXor, Finset.mem_singleton] at hz
            subst z
            exact (hmemY 0 v).mp hvY
        change (if (layeredXor k M wAux).tail (LayeredEdge.buy v) ⊆ X ∧
            ¬ (layeredXor k M wAux).head (LayeredEdge.buy v) ⊆ X
          then layeredXorFracSol k (LayeredEdge.buy v) else 0) =
          if v ∉ Y0 then 1 else 0
        by_cases hvY : v ∈ Y0
        · have hhead : (layeredXor k M wAux).head (LayeredEdge.buy v) ⊆ X :=
            hhead_iff.mpr hvY
          rw [ite_eq_right (by simp [htail, hhead]), ite_eq_right (by simp [hvY])]
        · have hhead : ¬ ((layeredXor k M wAux).head (LayeredEdge.buy v) ⊆ X) :=
            fun h => hvY (hhead_iff.mp h)
          rw [ite_eq_left ⟨htail, hhead⟩, ite_eq_left hvY]
          simp [layeredXorFracSol]
      have hfilter_eq : Bnon.filter (fun v : XorVert (k + 1) => v ∈ Y0) =
          Y0.erase 0 := by
        ext v
        simp [Bnon]
      have hBnon_card : Bnon.card = 2 ^ (k + 1) - 1 := by
        change (Finset.univ.erase (0 : XorVert (k + 1))).card = _
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          layered_vert_card]
      have h0Y : (0 : XorVert (k + 1)) ∈ Y0 := (hmemY 0 0).mpr hsrc
      have hcomp := Finset.card_filter_add_card_filter_not (s := Bnon)
        (p := fun v : XorVert (k + 1) => v ∈ Y0)
      have hcomp' : Y0.card - 1 + (Bnon.filter fun v => v ∉ Y0).card =
          2 ^ (k + 1) - 1 := by
        simpa [hfilter_eq, Finset.card_erase_of_mem h0Y, hBnon_card] using hcomp
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      rw [hpow] at hcomp'
      have h0Ypos : 0 < Y0.card := Finset.card_pos.mpr ⟨0, h0Y⟩
      have hcross_ge : 2 ^ k ≤ (Bnon.filter fun v => v ∉ Y0).card := by omega
      have hcut_eq : (∑ e ∈ (layeredXor k M wAux).edges, f e) =
          (Bnon.filter fun v => v ∉ Y0).card := by
        rw [layered_edges_sum k M wAux f]
        rw [Finset.sum_congr rfl hbuy_term]
        rw [Finset.sum_eq_zero haux_zero]
        have hcard_expr :
            (∑ v ∈ Bnon, if v ∉ Y0 then (1 : ℕ) else 0) =
              (Bnon.filter fun v => v ∉ Y0).card := by
          rw [← Finset.sum_filter]
          simp
        rw [hcard_expr, add_zero]
      change 2 ^ k ≤ ∑ e ∈ (layeredXor k M wAux).edges, f e
      rw [hcut_eq]
      exact hcross_ge

/-- Scaled fractional cost of `layeredXorFracSol k`. -/
theorem layeredXor_cutLP_cost (k M wAux : ℕ) :
    fracCost (layeredXor k M wAux) (layeredXorFracSol k) =
      (2 ^ (k + 1) - 1) * M + layeredAuxCount k * (wAux * 2 ^ k) := by
  unfold fracCost
  rw [layered_edges_sum]
  congr 1
  · have hbuy : ∀ v ∈ Finset.univ.erase (0 : XorVert (k + 1)),
        (layeredXor k M wAux).weight (LayeredEdge.buy v) *
          layeredXorFracSol k (LayeredEdge.buy v) = M := by
      intro v _
      simp [layeredXor, layeredXorFracSol]
    rw [Finset.sum_congr rfl hbuy, Finset.sum_const, smul_eq_mul]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, layered_vert_card]
  · have haux : ∀ e ∈ layeredAuxEdges k,
        (layeredXor k M wAux).weight e * layeredXorFracSol k e = wAux * 2 ^ k := by
      intro e he
      rcases e with x | ⟨i, x⟩ | ⟨i, x, y⟩
      · simp [layeredAuxEdges] at he
      · simp [layeredXor, layeredXorFracSol]
      · simp [layeredXor, layeredXorFracSol]
    rw [Finset.sum_congr rfl haux, Finset.sum_const, smul_eq_mul]
    rfl

/-- Main separation theorem (acyclic, single-head, `|tail| ≤ 2`, strictly positive weights):
for every `k : ℕ` (`d = k + 1`), choosing `M = layeredAuxCount k + 1` and `wAux = 1`
gives a feasible, acyclic, positive-weight instance with `OPT / LP_cut > (k + 1) / 3`. -/
theorem layeredXor_positive_unbounded_gap (k : ℕ) :
    let M := layeredAuxCount k + 1
    let I := layeredXor k M 1
    (∃ F, I.Feasible F) ∧
    (∀ e ∈ I.edges, 0 < I.weight e) ∧
    (∀ e ∈ I.edges, ∀ u ∈ I.tail e, ∀ v ∈ I.head e, topoRank u < topoRank v) ∧
    ∃ (x : LayeredEdge k → ℕ) (q : ℕ), 0 < q ∧
      (∀ e, x e ≤ q) ∧
      CutFeasible I x q ∧
      fracCost I x < 3 * M * q ∧
      ∀ F, I.Feasible F → (k + 1) * fracCost I x < 3 * q * I.cost F := by
  dsimp only
  let M := layeredAuxCount k + 1
  let I := layeredXor k M 1
  change (∃ F, I.Feasible F) ∧
    (∀ e ∈ I.edges, 0 < I.weight e) ∧
    (∀ e ∈ I.edges, ∀ u ∈ I.tail e, ∀ v ∈ I.head e, topoRank u < topoRank v) ∧
    ∃ (x : LayeredEdge k → ℕ) (q : ℕ), 0 < q ∧
      (∀ e, x e ≤ q) ∧
      CutFeasible I x q ∧
      fracCost I x < 3 * M * q ∧
      ∀ F, I.Feasible F → (k + 1) * fracCost I x < 3 * q * I.cost F
  have hMpos : 0 < M := by dsimp [M]; omega
  have hfeas : ∃ F, I.Feasible F := layeredXor_exists_feasible k M 1
  have hpos : ∀ e ∈ I.edges, 0 < I.weight e :=
    fun e he => layeredXor_pos_weights k M 1 hMpos (by decide) he
  have hacyc : ∀ e ∈ I.edges, ∀ u ∈ I.tail e, ∀ v ∈ I.head e, topoRank u < topoRank v :=
    fun e he u hu v hv => layeredXor_acyclic k M 1 he hu hv
  have hcost_lt : fracCost I (layeredXorFracSol k) < 3 * M * 2 ^ k := by
    have hcost : fracCost I (layeredXorFracSol k) =
        (2 ^ (k + 1) - 1) * M + layeredAuxCount k * (1 * 2 ^ k) :=
      layeredXor_cutLP_cost k M 1
    rw [hcost]
    have hA : layeredAuxCount k = M - 1 := by dsimp [M]
    rw [hA, one_mul]
    have h1 : (2 ^ (k + 1) - 1) * M < 2 ^ (k + 1) * M :=
      Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) one_pos) hMpos
    have h2 : (M - 1) * 2 ^ k < M * 2 ^ k :=
      Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hMpos one_pos) (by positivity)
    have hlt := Nat.add_lt_add h1 h2
    have hsum_eq : 2 ^ (k + 1) * M + M * 2 ^ k = 3 * M * 2 ^ k := by
      rw [pow_succ]
      ring
    exact lt_of_lt_of_eq hlt hsum_eq
  have hsep : ∀ F, I.Feasible F →
      (k + 1) * fracCost I (layeredXorFracSol k) < 3 * 2 ^ k * I.cost F := by
    intro F hF
    have hrank : (k + 1) * M ≤ I.cost F := layeredXor_rank_lower k M 1 hF
    have hmul : (k + 1) * fracCost I (layeredXorFracSol k) <
        (k + 1) * (3 * M * 2 ^ k) :=
      Nat.mul_lt_mul_of_pos_left hcost_lt (Nat.succ_pos k)
    have hle : (k + 1) * (3 * M * 2 ^ k) ≤ 3 * 2 ^ k * I.cost F := by
      calc
        (k + 1) * (3 * M * 2 ^ k) = 3 * 2 ^ k * ((k + 1) * M) := by ring
        _ ≤ 3 * 2 ^ k * I.cost F := Nat.mul_le_mul_left _ hrank
    exact lt_of_lt_of_le hmul hle
  refine ⟨hfeas, hpos, hacyc, ?_⟩
  refine ⟨layeredXorFracSol k, 2 ^ k, by positivity, layeredXorFracSol_le k, ?_, hcost_lt, ?_⟩
  · exact layeredXor_cutLP_feasible k M 1
  · simpa using hsep

end LeanLab.DirectedSteiner
