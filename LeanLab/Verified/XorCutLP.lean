module

public import LeanLab.Verified.XorFamily
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Unbounded separation between linear rank lower bound and full fractional Cut-LP

For every `d ≥ 1`, on `xorInstance d` (with `|V| = 2^d` vertices and `|T| = 2^d - 1` targets):
1. Any cut avoiding all free XOR edges has an `𝔽₂`-subspace on its source side, hence
   misses at least `2^(d-1)` nonzero vectors.
2. Assigning `x = 1 / 2^(d-1)` to each of the `2^d - 1` paid edges and `x = 1` to free
   edges satisfies EVERY directed B-cut at fractional cost `(2^d - 1) / 2^(d-1) = 2 - 2^(1-d) < 2`.
3. Summing over all `2^d - 1` kernel-hyperplane cuts proves the matching LP lower bound
   `LP_cut = 2 - 2^(1-d)`.
4. Combined with `xor_rank_lower` (`LB_rank = OPT = d`), the separation ratio `LB_rank / LP_cut`
   exceeds `d / 2`, which is `Θ(log |V|)` in the vertex count `|V| = 2^d` and grows
   unboundedly as `d → ∞`.
-/

@[expose] public section

namespace LeanLab.DirectedSteiner

open Finset Module

/-- Scaled B-cut inequalities. For `q > 0` these describe the cut constraints on `x e / q`.
The lower bound needs no variable upper bounds. The witness satisfies them by `xorFracSol_le`. -/
def CutFeasible {V E : Type*} [DecidableEq V] [DecidableEq E]
    (I : DirectedSteiner V E) (x : E → ℕ) (q : ℕ) : Prop :=
  ∀ X : Finset V, I.sources ⊆ X → ¬ I.targets ⊆ X →
    q ≤ ∑ e ∈ I.edges, if I.tail e ⊆ X ∧ ¬ I.head e ⊆ X then x e else 0

/-- Scaled fractional cost `q * LP_cost(x/q) = ∑ e ∈ I.edges, I.weight e * x e`. -/
def fracCost {V E : Type*} (I : DirectedSteiner V E) (x : E → ℕ) : ℕ :=
  ∑ e ∈ I.edges, I.weight e * x e

/-- Fractional solution `x(paid) = 1 / 2^(d-1)`, `x(free) = 1` (scaled by `q = 2^(d-1)`). -/
def xorFracSol (d : ℕ) : XorEdge d → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => 2 ^ (d - 1)

/-- The witness obeys the optional upper bounds on LP variables as well. -/
theorem xorFracSol_le {d : ℕ} (e : XorEdge d) : xorFracSol d e ≤ 2 ^ (d - 1) := by
  cases e with
  | inl v => exact Nat.one_le_pow _ _ (by decide)
  | inr p => exact le_rfl

/-- If `0 ∈ X ⊆ 𝔽₂^d` has no free XOR edge crossing out of `X`, then `X` is an `𝔽₂`-subspace. -/
theorem subspace_of_no_free_xor_cut {d : ℕ} {X : Finset (XorVert d)}
    (h0 : (0 : XorVert d) ∈ X)
    (hclosed : ∀ u ∈ X, ∀ v ∈ X, u + v ∈ X) :
    ∃ M : Submodule (ZMod 2) (XorVert d), (M : Set (XorVert d)) = (X : Set (XorVert d)) := by
  refine ⟨{ carrier := ↑X
            zero_mem' := h0
            add_mem' := fun {u v} hu hv => hclosed u hu v hv
            smul_mem' := ?_ }, rfl⟩
  intro a v hv
  rcases xor_scalar_cases a with rfl | rfl
  · rw [zero_smul]
    exact h0
  · rw [one_smul]
    exact hv

private theorem xor_subspace_card {d : ℕ} (M : Submodule (ZMod 2) (XorVert d)) :
    Nat.card M = 2 ^ finrank (ZMod 2) M := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card]

private theorem xor_card_of_carrier {d : ℕ} {M : Submodule (ZMod 2) (XorVert d)}
    {X : Finset (XorVert d)} (h : (M : Set (XorVert d)) = ↑X) : X.card = Nat.card M := by
  change X.card = Nat.card ↥(M : Set (XorVert d))
  rw [Nat.card_coe_set_eq, h, Set.ncard_coe_finset]

private theorem xor_vert_card (d : ℕ) : Fintype.card (XorVert d) = 2 ^ d := by
  simp [XorVert]

private theorem xor_finrank (d : ℕ) : finrank (ZMod 2) (XorVert d) = d :=
  (Module.finrank_pi (ZMod 2)).trans (Fintype.card_fin d)

private theorem xor_pow {d : ℕ} (hd : 1 ≤ d) : 2 ^ d = 2 * (2 : ℕ) ^ (d - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel hd]

/-- Every proper `𝔽₂`-subspace of `𝔽₂^d` has cardinality at most `2^(d-1)`. -/
theorem card_le_half_of_proper_subspace {d : ℕ} (hd : 1 ≤ d)
    (M : Submodule (ZMod 2) (XorVert d)) (hproper : M ≠ ⊤) :
    Nat.card M ≤ 2 ^ (d - 1) := by
  have h := Submodule.finrank_lt hproper
  rw [xor_finrank] at h
  rw [xor_subspace_card]
  exact Nat.pow_le_pow_right (by decide) ((Nat.le_sub_iff_add_le hd).mpr h)

private theorem xor_edges_sum {d : ℕ} (f : XorEdge d → ℕ) :
    ∑ e ∈ (xorInstance d).edges, f e =
      (∑ v ∈ univ.erase (0 : XorVert d), f (.inl v)) +
        ∑ p : XorVert d × XorVert d, f (.inr p) := by
  simp only [xorInstance]
  rw [sum_union, sum_image Sum.inl_injective.injOn, sum_image Sum.inr_injective.injOn]
  simp [disjoint_left]

private theorem xor_fracCost_eq {d : ℕ} (x : XorEdge d → ℕ) :
    fracCost (xorInstance d) x = ∑ v ∈ univ.erase (0 : XorVert d), x (.inl v) := by
  rw [fracCost, xor_edges_sum]
  simp [xorInstance]

-- On a closed source side only the purchases of missing vectors cross the cut.
private theorem xor_closed_cut_sum {d : ℕ} (x : XorEdge d → ℕ) {X : Finset (XorVert d)}
    (h0 : 0 ∈ X) (hc : ∀ u ∈ X, ∀ v ∈ X, u + v ∈ X) :
    (∑ e ∈ (xorInstance d).edges, if (xorInstance d).tail e ⊆ X ∧
        ¬ (xorInstance d).head e ⊆ X then x e else 0) =
      ∑ v ∈ univ.erase (0 : XorVert d), if v ∉ X then x (.inl v) else 0 := by
  rw [xor_edges_sum, ← add_zero (∑ v ∈ univ.erase (0 : XorVert d),
    if v ∉ X then x (.inl v) else 0)]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_eq_zero ?_)
  · intro v _
    simp [xorInstance, h0]
  · rintro ⟨u, v⟩ _
    apply ite_eq_right
    simp only [xorInstance, insert_subset_iff, singleton_subset_iff]
    exact fun ⟨⟨hu, hv⟩, hout⟩ => hout (hc u hu v hv)

private theorem xor_outside {d : ℕ} {X : Finset (XorVert d)} (h0 : 0 ∈ X) :
    ((univ.erase (0 : XorVert d)).filter fun v => v ∉ X) = Xᶜ := by
  rw [filter_erase, erase_eq_of_notMem (by simp [h0])]
  ext v
  simp

/-- `xorFracSol d / 2^(d-1)` satisfies every directed B-cut of `xorInstance d`. -/
theorem xor_cutLP_feasible {d : ℕ} (hd : 1 ≤ d) :
    CutFeasible (xorInstance d) (xorFracSol d) (2 ^ (d - 1)) := by
  intro X hs ht
  have h0 : (0 : XorVert d) ∈ X := singleton_subset_iff.mp hs
  by_cases hc : ∀ u ∈ X, ∀ v ∈ X, u + v ∈ X
  · obtain ⟨M, hM⟩ := subspace_of_no_free_xor_cut h0 hc
    have hproper : M ≠ ⊤ := by
      intro h
      apply ht
      intro v _
      change v ∈ (X : Set (XorVert d))
      rw [← hM, h]
      trivial
    have hcard := card_le_half_of_proper_subspace hd M hproper
    rw [xor_closed_cut_sum _ h0 hc, ← sum_filter, xor_outside h0]
    simp only [xorFracSol, sum_const, smul_eq_mul, mul_one, card_compl, xor_vert_card,
      xor_card_of_carrier hM, xor_pow hd]
    omega
  · push Not at hc
    obtain ⟨u, hu, v, hv, hout⟩ := hc
    have he : (.inr (u, v) : XorEdge d) ∈ (xorInstance d).edges := by simp [xorInstance]
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) he)
    simp [xorInstance, insert_subset_iff, hu, hv, hout, xorFracSol]

/-- Its scaled fractional cost is `2^d - 1`, so `LP_cost = (2^d - 1) / 2^(d-1) < 2`. -/
theorem xor_cutLP_cost (d : ℕ) :
    fracCost (xorInstance d) (xorFracSol d) = 2 ^ d - 1 := by
  rw [xor_fracCost_eq]
  simp [xorFracSol, card_erase_of_mem]

-- Dot product identifies the dual space with the vertex space.
private def xorKernel {d : ℕ} (a : XorVert d) : Finset (XorVert d) :=
  univ.filter fun v => a ⬝ᵥ v = 0

private theorem xor_kernel_zero {d : ℕ} (a : XorVert d) : 0 ∈ xorKernel a := by
  simp [xorKernel]

private theorem xor_kernel_card {d : ℕ} {a : XorVert d} (ha : a ≠ 0) :
    (xorKernel a).card = 2 ^ (d - 1) := by
  let f := dotProductEquiv (ZMod 2) (Fin d) a
  have hf : f ≠ 0 := (dotProductEquiv (ZMod 2) (Fin d)).map_ne_zero_iff.mpr ha
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  have hker : (LinearMap.ker f : Set (XorVert d)) = ↑(xorKernel a) := by
    ext v
    simp [LinearMap.mem_ker, f, xorKernel, dotProductEquiv_apply_apply]
  rw [xor_card_of_carrier hker, xor_subspace_card]
  have hdim' : finrank (ZMod 2) (LinearMap.ker f) + 1 = d := hdim.trans (xor_finrank d)
  rw [show finrank (ZMod 2) (LinearMap.ker f) = d - 1 by omega]

private theorem xor_kernel_cut {d : ℕ} {x : XorEdge d → ℕ} {q : ℕ}
    (hcut : CutFeasible (xorInstance d) x q) {a : XorVert d} (ha : a ≠ 0) :
    q ≤ ∑ v ∈ univ.erase (0 : XorVert d), if v ∉ xorKernel a then x (.inl v) else 0 := by
  have hc : ∀ u ∈ xorKernel a, ∀ v ∈ xorKernel a, u + v ∈ xorKernel a := by
    simp only [xorKernel, mem_filter, mem_univ, true_and]
    intro u hu v hv
    rw [dotProduct_add, hu, hv, zero_add]
  have ht : ¬ (xorInstance d).targets ⊆ xorKernel a := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    intro h
    have hmem : Pi.single i (1 : ZMod 2) ∈ (xorInstance d).targets := by
      simp [xorInstance, Pi.single_eq_zero_iff]
    exact hi (by simpa [xorKernel, dotProduct_single_one] using h hmem)
  rw [← xor_closed_cut_sum x (xor_kernel_zero a) hc]
  exact hcut _ (singleton_subset_iff.mpr (xor_kernel_zero a)) ht

-- By symmetry of the dot product, the normals charging v are precisely the
-- vectors outside the kernel of v. This counts the multiplicity of each payment.
private theorem xor_kernel_multiplicity {d : ℕ} (hd : 1 ≤ d) {v : XorVert d} (hv : v ≠ 0)
    (n : ℕ) :
    (∑ a ∈ univ.erase (0 : XorVert d), if v ∉ xorKernel a then n else 0) =
      2 ^ (d - 1) * n := by
  have h : ((univ.erase (0 : XorVert d)).filter fun a => v ∉ xorKernel a) =
      (xorKernel v)ᶜ := by
    rw [← xor_outside (xor_kernel_zero v)]
    exact filter_congr fun a _ => by simp [xorKernel, dotProduct_comm a v]
  rw [← sum_filter, h, sum_const, smul_eq_mul, card_compl, xor_vert_card, xor_kernel_card hv,
    xor_pow hd, two_mul, Nat.add_sub_cancel]

/-- Matching kernel-hyperplane dual lower bound: every Cut-LP feasible solution costs
at least `(2^d - 1) / 2^(d-1) = 2 - 2^(1-d)`. -/
theorem xor_cutLP_lower {d : ℕ} (hd : 1 ≤ d) {x : XorEdge d → ℕ} {q : ℕ}
    (hcut : CutFeasible (xorInstance d) x q) :
    (2 ^ d - 1) * q ≤ 2 ^ (d - 1) * fracCost (xorInstance d) x := by
  calc
    _ = ∑ _a ∈ univ.erase (0 : XorVert d), q := by
      simp [card_erase_of_mem]
    _ ≤ ∑ a ∈ univ.erase (0 : XorVert d), ∑ v ∈ univ.erase (0 : XorVert d),
          if v ∉ xorKernel a then x (.inl v) else 0 :=
      sum_le_sum fun _ ha => xor_kernel_cut hcut (mem_erase.mp ha).1
    _ = _ := by
      rw [sum_comm, xor_fracCost_eq, mul_sum]
      exact sum_congr rfl fun _ hv => xor_kernel_multiplicity hd (mem_erase.mp hv).1 _

/-- For every `d ≥ 1`, `LB_rank = OPT = d` while there is a Cut-LP feasible solution of
cost `< 2`, giving a separation ratio `OPT / LP_cut > d / 2` — i.e., `Θ(log |V|)` in the
vertex count `|V| = 2^d` — growing unboundedly as `d → ∞`. -/
theorem xor_unbounded_gap {d : ℕ} (hd : 1 ≤ d) :
    ∃ (x : XorEdge d → ℕ) (q : ℕ), 0 < q ∧
      CutFeasible (xorInstance d) x q ∧
      fracCost (xorInstance d) x < 2 * q ∧
      ∀ F, (xorInstance d).Feasible F →
        d * fracCost (xorInstance d) x < 2 * q * (xorInstance d).cost F := by
  have hlt : fracCost (xorInstance d) (xorFracSol d) < 2 * 2 ^ (d - 1) := by
    rw [xor_cutLP_cost, ← xor_pow hd]
    exact Nat.sub_lt (by positivity) one_pos
  refine ⟨xorFracSol d, 2 ^ (d - 1), by positivity, xor_cutLP_feasible hd, hlt, ?_⟩
  intro F hf
  calc
    _ < d * (2 * 2 ^ (d - 1)) := Nat.mul_lt_mul_of_pos_left hlt hd
    _ = 2 * 2 ^ (d - 1) * d := Nat.mul_comm _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (xor_rank_lower d hf)

end LeanLab.DirectedSteiner
