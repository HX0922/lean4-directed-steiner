# lean4-directed-steiner

Lean 4 (`v4.37.0`) + Mathlib4 formalization of the **Directed Steiner Hypertree (DSH)** problem (B-connectivity with shared hyperarc costs), certified lower bounds without enumerating exponential cuts, structural tractability, and unbounded separation from the full fractional Cut-LP.

## Verified Modules (`LeanLab/Verified/`, 0 `sorry`, 0 warnings)
- [`LeanLab/Verified/DirectedSteiner.lean`](LeanLab/Verified/DirectedSteiner.lean) — B-reachability (`Reach`), cut equivalence (`connects_iff_coversCuts`), executable closure (`active`/`closure`), exact small-instance solver (`optimum`), and equivalence with rooted DSH (`optimum_eq_iff_dsh`).
- [`LeanLab/Verified/SteinerSharing.lean`](LeanLab/Verified/SteinerSharing.lean) — Mandatory relation deletion criterion (`requires_iff`), joint state-table lower bounds (`Checks.bound`), shared-budget composition (`sum_bounds`), additive-vs-fractional cut bound, and a machine-checked 3-terminal gap (`LP = 3 < OPT = 4`).
- [`LeanLab/Verified/SteinerRank.lean`](LeanLab/Verified/SteinerRank.lean) — Linear-subspace observation rank (`obsRank`), dimension submodularity (`rank_gain_mono`), and one-pass local-to-global lower bounds (`rank_bound`, `rank_family_bound`).
- [`LeanLab/Verified/ChainPotential.lean`](LeanLab/Verified/ChainPotential.lean) — Chain potential lower bound (`potential_le_cost`), computable `chainPotential` convergence & bound (`chainLowerBound_le_cost`), and multi-target cost splitting (`split_potential_le_cost`).
- [`LeanLab/Verified/HypergraphReductions.lean`](LeanLab/Verified/HypergraphReductions.lean) — MSO closure characterization (`reach_iff_forall_closed`), OPT-preserving hub reduction (`hubReduction_optimum_eq`, `|head| = 1`), and OPT-preserving tail binarization (`splitTailStep_optimum_eq`, `|tail| ≤ 2`).
- [`LeanLab/Verified/MandatoryPoset.lean`](LeanLab/Verified/MandatoryPoset.lean) — Combinatorial reachable state-space upper bound `∏ (|C_i| + 1) ≤ (n + 1)^w` under bounded mandatory-poset width `w` (`card_reachableClosures_le_pow`).
- [`LeanLab/Verified/XorFamily.lean`](LeanLab/Verified/XorFamily.lean) — Infinite $\mathbb F_2^d$ XOR hypergraph family showing `OPT = LB_rank = d` (`xor_optimum_eq`).
- [`LeanLab/Verified/XorCutLP.lean`](LeanLab/Verified/XorCutLP.lean) — Exact full Cut-LP value `2 - 2^(1-d) < 2` (`xor_cutLP_feasible`, `xor_cutLP_lower`) and unbounded separation `OPT / LP_cut > d / 2 = Θ(log |V|)` (`xor_unbounded_gap`).

## Docs & Experiments
- [`docs/DirectedSteiner.md`](docs/DirectedSteiner.md) — Mathematical formulation and Lean mapping
- [`docs/SteinerSharing.md`](docs/SteinerSharing.md) — Linear rank certificates, joint state bounds, and $\mathbb F_2^d$ gap derivation
- [`docs/PROJECT_CHARTER.md`](docs/PROJECT_CHARTER.md) — Formalization roadmap and lemma DAG
- [`docs/experiments/2026-12-18-hyperpath-lp-screening.md`](docs/experiments/2026-12-18-hyperpath-lp-screening.md) — Empirical screening (`LB_chain` vs. layered LP vs. `OPT`)
- [`docs/references/README.md`](docs/references/README.md) — Reference index (PDFs omitted)

## Verification

```bash
bash scripts/verify_lean.sh
```
