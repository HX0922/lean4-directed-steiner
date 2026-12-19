# lean4-directed-steiner

Lean 4 (`v4.37.0`) + Mathlib4 formalization of the **Directed Steiner Hypertree (DSH)** problem (B-connectivity with shared hyperarc costs), certified lower bounds without enumerating exponential cuts, several exactly solvable special cases (no complete tractability characterization; the general problem is NP-complete), and an F₂^d construction on which a linear-rank certificate attains OPT while the full Cut-LP stays below 2 (the ratio grows with the parameter, logarithmically in |V| on this family; Ω(log n) Cut-LP gaps per se are classical via set cover).

**Start with [`docs/RESULTS.md`](docs/RESULTS.md)** (Chinese): every claim is tagged by evidence level (Lean-checked / `native_decide` / experiment / literature / paper argument), with limitations listed.

## Verified Modules (`LeanLab/Verified/`, 16 modules, 0 `sorry`, 0 warnings)
- [`LeanLab/Verified/DirectedSteiner.lean`](LeanLab/Verified/DirectedSteiner.lean) — B-reachability (`Reach`), cut equivalence (`connects_iff_coversCuts`), executable closure (`active`/`closure`), exact small-instance solver (`optimum`), and equivalence with rooted DSH (`optimum_eq_iff_dsh`).
- [`LeanLab/Verified/SteinerSharing.lean`](LeanLab/Verified/SteinerSharing.lean) — Mandatory relation deletion criterion (`requires_iff`), joint state-table lower bounds (`Checks.bound`), shared-budget composition (`sum_bounds`), additive-vs-fractional cut bound, and a machine-checked 3-terminal gap (`LP = 3 < OPT = 4`).
- [`LeanLab/Verified/SteinerRank.lean`](LeanLab/Verified/SteinerRank.lean) — Linear-subspace observation rank (`obsRank`), dimension submodularity (`rank_gain_mono`), and one-pass local-to-global lower bounds (`rank_bound`, `rank_family_bound`).
- [`LeanLab/Verified/ChainPotential.lean`](LeanLab/Verified/ChainPotential.lean) — Chain potential lower bound (`potential_le_cost`), computable `chainPotential` convergence & bound (`chainLowerBound_le_cost`), and multi-target cost splitting (`split_potential_le_cost`).
- [`LeanLab/Verified/HypergraphReductions.lean`](LeanLab/Verified/HypergraphReductions.lean) — Closure characterization (`reach_iff_forall_closed`; MSO-expressible, the Courcelle application itself is not formalized), OPT-preserving hub reduction (`hubReduction_optimum_eq`, `|head| = 1`), and OPT-preserving tail binarization (`splitTailStep_optimum_eq`, `|tail| ≤ 2`).
- [`LeanLab/Verified/MandatoryPoset.lean`](LeanLab/Verified/MandatoryPoset.lean) — Combinatorial reachable state-space upper bound `∏ (|C_i| + 1) ≤ (n + 1)^w` under bounded mandatory-poset width `w` (`card_reachableClosures_le_pow`).
- [`LeanLab/Verified/XorFamily.lean`](LeanLab/Verified/XorFamily.lean) — Infinite $\mathbb F_2^d$ XOR hypergraph family showing `OPT = LB_rank = d` (`xor_optimum_eq`).
- [`LeanLab/Verified/XorCutLP.lean`](LeanLab/Verified/XorCutLP.lean) — Exact full Cut-LP value `2 - 2^(1-d) < 2` (`xor_cutLP_feasible`, `xor_cutLP_lower`) and separation `OPT / LP_cut > d / 2`, i.e. logarithmic in |V| on this family (`xor_unbounded_gap`).
- [`LeanLab/Verified/GreedySpan.lean`](LeanLab/Verified/GreedySpan.lean) — Formalization of the classical linear-matroid min-weight-basis greedy (`buy_minimal`) and layered rank-deficit formula (`layerBound_le`, `layerBound_eq_iff`).
- [`LeanLab/Verified/WeightedXor.lean`](LeanLab/Verified/WeightedXor.lean) — Weighted $\mathbb F_2^d$ XOR Steiner instances solved exactly by executable elimination + greedy span (`solve_eq_optimum`, `xor_optimum_eq_layers`).
- [`LeanLab/Verified/ClosureDP.lean`](LeanLab/Verified/ClosureDP.lean) — Exactness of the DP over `reachableClosures` (`closureDP_eq_optimum`). Polynomial running time is not formalized (the reference implementation enumerates states via powerset).
- [`LeanLab/Verified/XorAcyclicPositive.lean`](LeanLab/Verified/XorAcyclicPositive.lean) — Acyclic, strictly-positive-weight, `|head| = 1`, `|tail| ≤ 2` layered XOR family proving `OPT / LP_cut > (k + 1) / 3`, logarithmic in |V| on this family (`layeredXor_positive_unbounded_gap`).
- [`LeanLab/Verified/CutPacking.lean`](LeanLab/Verified/CutPacking.lean) — Sparse fractional B-cut packing soundness (`cutPacking_le_cost`, `checkPacking_sound`), exact nested packing ceiling (`nested_cutPacking_le_chainLowerBound`), and `chainLowerBound_le_fracCost`.
- [`LeanLab/Verified/MandatoryPrice.lean`](LeanLab/Verified/MandatoryPrice.lean) — General monotone submodular / polymatroid lower bound (`polymatroid_le_cost`), mandatory-fact residual pricing (`bound_le_cost`), and a decidable criterion for when the mandatory floor bound is tight, with solution recovery (`optimum_eq_floor_iff`, `solve_sound`).
- [`LeanLab/Verified/AutomaticRank.lean`](LeanLab/Verified/AutomaticRank.lean) — Automatic binary rank lower bound from two same-order greedy completions (`bound_le_cost`, `candidate_optimal_iff`, `solve_sound`).
- [`LeanLab/Verified/ReachSlice.lean`](LeanLab/Verified/ReachSlice.lean) — Forward-backward pruning preserves exact `OPT`, full fractional Cut-LP, and `LB_chain`, lifting pruned cut certificates and optimal solutions directly back to full hypergraphs (`ValidSlice.optimum_eq`, `ValidSlice.lift_packing`, `ValidSlice.certify`).

## Docs & Experiments
- [`docs/DirectedSteiner.md`](docs/DirectedSteiner.md) — Mathematical formulation and Lean mapping
- [`docs/SteinerSharing.md`](docs/SteinerSharing.md) — Linear rank certificates, joint state bounds, and $\mathbb F_2^d$ gap derivation
- [`docs/PROJECT_CHARTER.md`](docs/PROJECT_CHARTER.md) — Formalization roadmap, module dependency graph, and audit table
- [`docs/experiments/2026-12-18-hyperpath-lp-screening.md`](docs/experiments/2026-12-18-hyperpath-lp-screening.md) — Empirical screening (`LB_chain` vs. layered LP vs. `OPT`)
- [`docs/experiments/2026-12-19-shannon-ceiling.md`](docs/experiments/2026-12-19-shannon-ceiling.md) — Monotone submodular / Shannon LP ceiling vs. full Cut-LP and `LB_chain` on K&K-type and XOR benchmarks
- [`docs/experiments/2026-12-19-cut-packing.md`](docs/experiments/2026-12-19-cut-packing.md) — Non-nested dual-ascent cut packing, mandatory pricing, automatic binary rank, and Lean-checked certificates
- [`docs/experiments/2026-12-19-real-networks.md`](docs/experiments/2026-12-19-real-networks.md) — Unit-weight benchmark on 4,834 single-target NCI-PID + Reactome instances: non-nested cut packing matches a feasible solution on all of them (no ILP). 1,837 instances have a single edge after pruning; all 650 instances where `LB_chain` is not tight are closed. No worst-case guarantee
- [`docs/experiments/2026-12-19-reach-slice.md`](docs/experiments/2026-12-19-reach-slice.md) — Full-graph lifting of pruned certificates on NCI-PID & Reactome pathways
- [`docs/references/README.md`](docs/references/README.md) — Reference index (PDFs omitted)

## Verification

```bash
bash scripts/verify_lean.sh
```
