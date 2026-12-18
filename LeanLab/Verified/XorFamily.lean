module

public import LeanLab.Verified.DirectedSteiner
public import LeanLab.Verified.SteinerRank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Infinite F₂^d XOR hypergraph family: exact OPT = d via linear rank

Vertices are vectors in `XorVert d := Fin d → ZMod 2`, with source `0` and all nonzero
vectors as targets. Each nonzero vector may be bought directly from `0` at unit cost,
and any pair `(u, v)` yields `u + v` for free.

- Lower bound (`OPT ≥ d`): apply `rank_bound` with `U v = span {v}`. A purchase adds
  at most one dimension and an XOR adds none.
- Upper bound (`OPT ≤ d`): purchasing the `d` standard basis vectors together with free
  XOR closure reaches every vector in `Fin d → ZMod 2`.
-/

@[expose] public section

namespace LeanLab.DirectedSteiner

open Finset Module

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev XorVert (d : ℕ) := Fin d → ZMod 2

abbrev XorEdge (d : ℕ) := XorVert d ⊕ (XorVert d × XorVert d)

/-- The `d`-dimensional F₂ XOR hypergraph instance (`|T| = 2^d - 1`, `OPT = d`). -/
def xorInstance (d : ℕ) : DirectedSteiner (XorVert d) (XorEdge d) where
  edges :=
    (Finset.univ.erase (0 : XorVert d)).image Sum.inl ∪
      (Finset.univ : Finset (XorVert d × XorVert d)).image Sum.inr
  tail
    | Sum.inl _ => {0}
    | Sum.inr (u, v) => {u, v}
  head
    | Sum.inl v => {v}
    | Sum.inr (u, v) => {u + v}
  weight
    | Sum.inl _ => 1
    | Sum.inr _ => 0
  sources := {0}
  targets := Finset.univ.erase 0

/-- Each nonzero vector spans a line. The source spans the zero space. -/
noncomputable def xorLabel (d : ℕ) (v : XorVert d) : Submodule (ZMod 2) (XorVert d) :=
  Submodule.span (ZMod 2) {v}

theorem xor_scalar_cases (z : ZMod 2) : z = 0 ∨ z = 1 :=
  (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) z

private theorem xor_rank_of_sup {d : ℕ} {X : Finset (XorVert d)}
    {M : Submodule (ZMod 2) (XorVert d)} (h : X.sup (xorLabel d) = M) :
    obsRank (xorLabel d) X = finrank (ZMod 2) M := by
  subst M
  rfl

private theorem xor_label_zero (d : ℕ) : xorLabel d 0 = ⊥ :=
  Submodule.span_zero_singleton _

theorem xor_rankCharge_le_weight (d : ℕ) {e : XorEdge d} (he : e ∈ (xorInstance d).edges) :
    (xorInstance d).rankCharge (xorLabel d) e ≤ (xorInstance d).weight e := by
  unfold rankCharge
  rcases e with v | ⟨u, v⟩
  · have hv : v ≠ 0 := by simpa [xorInstance] using he
    have h : ((xorInstance d).sources ∪ (xorInstance d).tail (.inl v) ∪
        (xorInstance d).head (.inl v)).sup (xorLabel d) = xorLabel d v := by
      simp only [xorInstance, sup_union, sup_singleton, xor_label_zero, bot_sup_eq]
    rw [xor_rank_of_sup h, xorLabel, finrank_span_singleton hv]
    exact Nat.sub_le _ _
  · have h : xorLabel d (u + v) ≤ xorLabel d u ⊔ xorLabel d v :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.add_mem_sup
        (Submodule.mem_span_singleton_self _) (Submodule.mem_span_singleton_self _))
    have h₁ : ((xorInstance d).sources ∪ (xorInstance d).tail (.inr (u, v))).sup
        (xorLabel d) = xorLabel d u ⊔ xorLabel d v := by
      simp only [xorInstance, sup_union, sup_insert, sup_singleton, xor_label_zero, bot_sup_eq]
    have h₂ : ((xorInstance d).sources ∪ (xorInstance d).tail (.inr (u, v)) ∪
        (xorInstance d).head (.inr (u, v))).sup (xorLabel d) = xorLabel d u ⊔ xorLabel d v := by
      rw [sup_union, h₁]
      exact sup_eq_left.mpr (by simpa only [xorInstance, sup_singleton] using h)
    rw [xor_rank_of_sup h₂, xor_rank_of_sup h₁, Nat.sub_self]
    exact Nat.zero_le _

theorem xor_obsRank_targets (d : ℕ) :
    obsRank (xorLabel d) ((xorInstance d).sources ∪ (xorInstance d).targets) -
      obsRank (xorLabel d) (xorInstance d).sources = d := by
  have hs : (xorInstance d).sources.sup (xorLabel d) = ⊥ := by
    rw [show (xorInstance d).sources = {0} from rfl, sup_singleton, xor_label_zero]
  have ht : ((xorInstance d).sources ∪ (xorInstance d).targets).sup (xorLabel d) = ⊤ := by
    apply top_unique
    intro v _
    have hv : v ∈ (xorInstance d).sources ∪ (xorInstance d).targets := by
      simp [xorInstance]
    exact (Finset.le_sup (f := xorLabel d) hv) (Submodule.mem_span_singleton_self _)
  rw [xor_rank_of_sup ht, xor_rank_of_sup hs, finrank_top, finrank_bot, Nat.sub_zero]
  exact (Module.finrank_pi (ZMod 2)).trans (Fintype.card_fin d)

/-- Linear rank lower bound: every feasible selection for `xorInstance d` costs at least `d`. -/
theorem xor_rank_lower (d : ℕ) {F : Finset (XorEdge d)} (hf : (xorInstance d).Feasible F) :
    d ≤ (xorInstance d).cost F := by
  simpa only [one_mul, xor_obsRank_targets] using
    (xorInstance d).rank_bound (xorLabel d) 1 1
      (fun e he => by simpa only [one_mul] using xor_rankCharge_le_weight d he) hf

/-- Buy the `d` standard basis vectors and take all free XOR edges. -/
def xorBasisEdges (d : ℕ) : Finset (XorEdge d) :=
  (Finset.univ : Finset (Fin d)).image (fun i => Sum.inl (Pi.single i (1 : ZMod 2))) ∪
    (Finset.univ : Finset (XorVert d × XorVert d)).image Sum.inr

theorem xor_basis_cost (d : ℕ) : (xorInstance d).cost (xorBasisEdges d) = d := by
  have inj : Function.Injective (fun i : Fin d =>
      (Sum.inl (Pi.single i (1 : ZMod 2)) : XorEdge d)) := by
    intro i j h
    by_contra hij
    have heq := congrFun (Sum.inl.inj h) i
    simp [Pi.single_eq_of_ne hij] at heq
  unfold cost xorBasisEdges
  rw [sum_union, sum_image inj.injOn, sum_image Sum.inr_injective.injOn]
  · simp [xorInstance]
  · simp [disjoint_left]

private theorem xor_basis_reach_add {d : ℕ} (u v : XorVert d)
    (hu : (xorInstance d).Reach (xorBasisEdges d) u)
    (hv : (xorInstance d).Reach (xorBasisEdges d) v) :
    (xorInstance d).Reach (xorBasisEdges d) (u + v) := by
  apply Reach.fire (e := .inr (u, v))
  · simp [xorBasisEdges]
  · intro w hw
    change w ∈ ({u, v} : Finset (XorVert d)) at hw
    rcases mem_insert.mp hw with rfl | hw
    · exact hu
    · rwa [mem_singleton.mp hw]
  · exact mem_singleton_self _

theorem xor_basis_feasible (d : ℕ) : (xorInstance d).Feasible (xorBasisEdges d) := by
  constructor
  · intro e he
    rcases mem_union.mp he with h | h
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      simp [xorInstance, Pi.single_eq_zero_iff]
    · exact mem_union_right _ h
  · intro v _
    have src : (xorInstance d).Reach (xorBasisEdges d) 0 := .source (mem_singleton_self _)
    -- Induct on the support of the coordinate expansion (its Hamming weight).
    have expand : (∑ i ∈ univ.filter (fun i => v i ≠ 0), Pi.single i (v i)) = v := by
      simpa only [ne_eq, Pi.single_eq_zero_iff] using
        (sum_filter_ne_zero (f := fun i => Pi.single i (v i)) univ).trans (univ_sum_single v)
    rw [← expand]
    apply sum_induction _ _ xor_basis_reach_add src
    intro i hi
    rw [(xor_scalar_cases (v i)).resolve_left (mem_filter.mp hi).2]
    apply Reach.fire (e := .inl (Pi.single i 1))
    · exact mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
    · intro u hu
      change u ∈ ({0} : Finset (XorVert d)) at hu
      rwa [mem_singleton.mp hu]
    · exact mem_singleton_self _

theorem xor_basis_optimal (d : ℕ) : (xorInstance d).Optimal (xorBasisEdges d) := by
  exact ⟨xor_basis_feasible d, fun _ hf => (xor_basis_cost d).le.trans (xor_rank_lower d hf)⟩

/-- Exact optimum of the `d`-dimensional F₂ XOR family is `d`. -/
theorem xor_optimum_eq (d : ℕ) : (xorInstance d).optimum = (d : ℕ) := by
  exact ((xorInstance d).optimum_eq_iff d).mpr ⟨_, xor_basis_optimal d, xor_basis_cost d⟩

end LeanLab.DirectedSteiner
