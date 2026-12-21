# lean4-directed-steiner

This project formalizes the Directed Steiner Hypertree problem in Lean 4 v4.37.0 and Mathlib4. All inputs of a hyperarc must be available before it fires. Its outputs may be reused by several terminals at a single cost.

- On feasible instances, the best packing of cuts whose source sides form an inclusion chain equals the chain lower bound. The search for more general sparse packings has no proven approximation ratio.
- Linear rank can exceed the full cut LP. On a specific XOR family in dimension $d\ge 1$, rank attains the integer optimum $d$ and the cut LP equals $2-2^{1-d}$. The separation is strict for $d\ge 2$. Large integrality gaps were already known for directed graphs.
- Exact results include a minimum-weight basis algorithm for full-space XOR targets and a bound on reachable states under a chain cover of the mandatory preorder. The Lean reference DP enumerates a powerset and is proved correct. We have no general tractability classification.

[Research summary and scope of verification](docs/RESULTS.md) (Chinese) distinguishes machine-checked theorems, numerical observations, mathematical arguments and literature.

## Verified modules

- [`LeanLab/Verified/DirectedSteiner.lean`](LeanLab/Verified/DirectedSteiner.lean) — B-reachability (`Reach`), cut equivalence (`connects_iff_coversCuts`), executable closure (`active`/`closure`), exact small-instance solver (`optimum`), and optimal-value equivalence with rooted DSH for disjoint source and terminal sets (`optimum_eq_iff_dsh`).
- [`LeanLab/Verified/SteinerSharing.lean`](LeanLab/Verified/SteinerSharing.lean) — Mandatory relation deletion criterion (`requires_iff`), joint state-table lower bounds (`Checks.bound`), shared-budget composition (`sum_bounds`), additive-vs-fractional cut bound, and a machine-checked 3-terminal gap (`LP = 3 < OPT = 4`).
- [`LeanLab/Verified/SteinerRank.lean`](LeanLab/Verified/SteinerRank.lean) — Linear-subspace observation rank (`obsRank`), dimension submodularity (`rank_gain_mono`), and one-pass local-to-global lower bounds (`rank_bound`, `rank_family_bound`).
- [`LeanLab/Verified/ChainPotential.lean`](LeanLab/Verified/ChainPotential.lean) — Chain potential lower bound (`potential_le_cost`), computable `chainPotential` convergence & bound (`chainLowerBound_le_cost`), and multi-target cost splitting (`split_potential_le_cost`).
- [`LeanLab/Verified/HypergraphReductions.lean`](LeanLab/Verified/HypergraphReductions.lean) — Closure characterization (`reach_iff_forall_closed`, with no formalized treewidth algorithm), OPT-preserving hub reduction (`hubReduction_optimum_eq`, `|head| = 1`), and one step of OPT-preserving tail binarization (`splitTailStep_optimum_eq` merges two inputs).
- [`LeanLab/Verified/MandatoryPoset.lean`](LeanLab/Verified/MandatoryPoset.lean) — Combinatorial reachable state-space upper bound `∏ (|C_i| + 1) ≤ (n + 1)^w` given a cover of the mandatory preorder by `w` chains (`card_reachableClosures_le_pow`).
- [`LeanLab/Verified/XorFamily.lean`](LeanLab/Verified/XorFamily.lean) — Infinite $\mathbb F_2^d$ XOR hypergraph family showing `OPT = LB_rank = d` (`xor_optimum_eq`).
- [`LeanLab/Verified/XorCutLP.lean`](LeanLab/Verified/XorCutLP.lean) — For `d ≥ 1`, exact full Cut-LP value `2 - 2^(1-d) < 2` (`xor_cutLP_feasible`, `xor_cutLP_lower`) and separation `OPT / LP_cut > d / 2`, i.e. logarithmic in |V| on this family (`xor_unbounded_gap`).
- [`LeanLab/Verified/GreedySpan.lean`](LeanLab/Verified/GreedySpan.lean) — Formalization of the classical linear-matroid min-weight-basis greedy (`buy_minimal`) and layered rank-deficit formula (`layerBound_le`, `layerBound_eq_iff`).
- [`LeanLab/Verified/WeightedXor.lean`](LeanLab/Verified/WeightedXor.lean) — Weighted $\mathbb F_2^d$ XOR Steiner instances with free sums and full-space targets solved exactly by executable elimination + greedy span (`solve_eq_optimum`, `xor_optimum_eq_layers`).
- [`LeanLab/Verified/ClosureDP.lean`](LeanLab/Verified/ClosureDP.lean) — Exactness of the DP over `reachableClosures` (`closureDP_eq_optimum`). Polynomial running time is not formalized (the reference implementation enumerates states via powerset).
- [`LeanLab/Verified/XorAcyclicPositive.lean`](LeanLab/Verified/XorAcyclicPositive.lean) — Acyclic, strictly-positive-weight, `|head| = 1`, `|tail| ≤ 2` layered XOR family proving `OPT / LP_cut > (k + 1) / 3`, a logarithmic lower bound on this family (`layeredXor_positive_unbounded_gap`).
- [`LeanLab/Verified/CutPacking.lean`](LeanLab/Verified/CutPacking.lean) — Sparse fractional B-cut packing soundness (`cutPacking_le_cost`, `checkPacking_sound`), optimal nested packing value on feasible instances (`nested_cutPacking_le_chainLowerBound`, `chainSide_isCutPacking`), and `chainLowerBound_le_fracCost`.
- [`LeanLab/Verified/MandatoryPrice.lean`](LeanLab/Verified/MandatoryPrice.lean) — General monotone submodular / polymatroid lower bound (`polymatroid_le_cost`), mandatory-fact residual pricing (`bound_le_cost`), and a decidable criterion for when the mandatory floor bound is tight, with solution recovery (`optimum_eq_floor_iff`, `solve_sound`).
- [`LeanLab/Verified/AutomaticRank.lean`](LeanLab/Verified/AutomaticRank.lean) — Automatic binary rank lower bound from two same-order greedy completions (`bound_le_cost`, `candidate_optimal_iff`, `solve_sound`).
- [`LeanLab/Verified/ReachSlice.lean`](LeanLab/Verified/ReachSlice.lean) — Forward-backward pruning preserves exact `OPT`, full fractional Cut-LP, and, on feasible instances, `LB_chain`, lifting pruned cut certificates and optimal solutions directly back to full hypergraphs (`ValidSlice.optimum_eq`, `ValidSlice.lift_packing`, `ValidSlice.certify`).
- [`LeanLab/Verified/CutTriangle.lean`](LeanLab/Verified/CutTriangle.lean) — Mandatory-edge sufficiency for exact Cut-LP under all nonnegative weights (`mandatoryEdges_le_fracCost`), single-edge deletion certificate for half-integral full-cut feasibility (`cutFeasible_of_deletions`), and interacting-cut integrality-gap certification (`triangle_le_cost`).
- [`LeanLab/Verified/SunflowerCompression.lean`](LeanLab/Verified/SunflowerCompression.lean) — Counterexample showing naive petal deletion breaks feasibility (`sunflowerCounterexample_optimum`, `sunflowerCounterexample_delete_petal_infeasible`), OPT-preserving common-core factoring (`factorCore_optimum_eq`, `factorCore_multiTail_card_le`), and prerequisite-dominance arc deletion (`dominance_delete_optimum_eq`).
- [`LeanLab/Verified/SunflowerCutLP.lean`](LeanLab/Verified/SunflowerCutLP.lean) — Bidirectional preservation of the full fractional Cut-LP and sparse cut packings under common-core factoring (`factorCore_cutFeasible_iff`, `factorCore_lift_packing`, `factorCore_project_packing`), together with chain-bound non-increase (`factorCore_chainLowerBound_le`) and a strict `2 → 1` drop counterexample (`CoreCut.chainExample_drop`).
- [`LeanLab/Verified/TailReduction.lean`](LeanLab/Verified/TailReduction.lean) — Simultaneous cycle-safe minimization of redundant tail vertices (`pruneTail_minimal`) preserving reachability, `OPT`, full Cut-LP, sparse packings, and `chainLowerBound` (`ValidTails.optimum_eq`, `ValidTails.cutFeasible_iff`, `ValidTails.chainLowerBound_eq`).
- [`LeanLab/Verified/TentacleFPT.lean`](LeanLab/Verified/TentacleFPT.lean) — Reduction of single-tail subproblems to directed Steiner trees with exact singleton-target chain bound (`singleTailSub_hub_digraph`, `singleTail_singleton_target_optimum`), exact zero-double-counting multi-tail schedule decomposition (`optimum_eq_iff_schedule`, `optimum_eq_top_iff_schedule`), and parameter bounds `2|M| ≤ τ` and `∑ |D_j| ≤ |T| + τ` (enumeration algorithm and runtime bounds are not formalized).

## Docs & Experiments
- [`docs/DirectedSteiner.md`](docs/DirectedSteiner.md) — Mathematical formulation and Lean mapping
- [`docs/SteinerSharing.md`](docs/SteinerSharing.md) — Linear rank certificates, joint state bounds, and $\mathbb F_2^d$ gap derivation
- [`docs/PROJECT_CHARTER.md`](docs/PROJECT_CHARTER.md) — Formalization roadmap, module dependency graph, and theorem index
- [`docs/experiments/2026-12-18-hyperpath-lp-screening.md`](docs/experiments/2026-12-18-hyperpath-lp-screening.md) — Empirical screening (`LB_chain` vs. layered LP vs. `OPT`)
- [`docs/experiments/2026-12-19-shannon-ceiling.md`](docs/experiments/2026-12-19-shannon-ceiling.md) — Monotone submodular / Shannon LP ceiling vs. full Cut-LP and `LB_chain` on K&K-type and XOR benchmarks
- [`docs/experiments/2026-12-19-cut-packing.md`](docs/experiments/2026-12-19-cut-packing.md) — Non-nested dual-ascent cut packing, mandatory pricing, automatic binary rank, and Lean-checked certificates
- [`docs/experiments/2026-12-19-real-networks.md`](docs/experiments/2026-12-19-real-networks.md) — Two unit-cost graphs with 4,834 reachable single targets. Checked packings match feasible costs after a second pass on five targets. Mandatory edges alone suffice for 3,149 targets. The chain bound is loose and mandatory edges alone are insufficient on 532 targets. Only selected instances were checked in Lean.
- [`docs/experiments/2026-12-19-reach-slice.md`](docs/experiments/2026-12-19-reach-slice.md) — Full-graph lifting of pruned certificates on NCI-PID & Reactome pathways
- [`docs/experiments/2026-12-19-random-weights.md`](docs/experiments/2026-12-19-random-weights.md) — Synthetic positive integer weight perturbations across 16,168 unique `(target, weight)` runs, all matched by exact rational packing and feasible certificates
- [`docs/experiments/2026-12-19-cut-triangle.md`](docs/experiments/2026-12-19-cut-triangle.md) — Strictly positive integer weight counterexample on NCI-PID target 4785 (`LP = 40 < OPT = 41`, Lean-checked on the full graph with `native_decide`; parametric family `37 + 3k` vs. `37 + 4k`)
- [`docs/experiments/2026-12-21-safe-compression.md`](docs/experiments/2026-12-21-safe-compression.md) (with [`2026-12-21-sunflower-compression.md`](docs/experiments/2026-12-21-sunflower-compression.md)) — Iterative `factorCore` + `Dominates` compression on 2,000 random tiny graphs and 4,834 real unit-weight targets (`τ` reduced by 30.4% overall and 31.5% on the 532 hard-core targets with 4,834/4,834 OPT match); `TentacleFPT` prototype (`|M| ≤ 8`) matches OPT on 3,566/3,566 small instances but covers only 39/532 (7.3%) hard-core targets
- [`docs/references/README.md`](docs/references/README.md) — Reference index (PDFs omitted)

## Verification

```bash
bash scripts/verify_lean.sh
```

This builds 21 verified modules and audits the axiom dependencies of 60 selected declarations, including one basic example. External datasets and generated instance certificates are excluded.
