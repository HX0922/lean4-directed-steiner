# 有向超图 Steiner 问题的形式化范围与模块索引

项目于 2026-12-18 立项，工具链为 Lean 4 与 Mathlib4 v4.37.0。[研究进展](RESULTS.md)按 Lean 定理、实验结果、纸面论证和文献列出证据。这里保留模块编号、贡献和依赖，便于查找证明。

## 1. 两个研究问题

在单次选边模型中，一条超边的所有输入齐备后可同时得到全部输出。共用的边只计一次费用。源集和终点集可以含多个顶点。

1. **怎样构造无需列出全部割的下界？** 对可行实例，所有源侧按包含关系排列的割打包，其最大值等于链下界。允许不可比割可获得更好的打包，但仍受全割 LP 限制。线性秩是另一种证书。在维数至少为 2 的基本异或族上，它严格超过全割 LP 并达到 OPT。分层正权族证明了比值下界，未给出精确费用公式。
2. **哪些共享结构可以精确求解？** 免费闭包实现线性张成且目标为全空间时，可用最小权基。另一条路线按必需预序的链覆盖限制可达闭包数。Lean 已证明状态数界和 DP 正确性，参考实现仍枚举幂集。固定链数时前向生成状态的运行时间分析见[共享费用与状态空间](SteinerSharing.md)。

ATG 提供启发，现有定理没有把渐近价格等同于单次选边费用。原版分层 LP 在[样本筛选](experiments/2026-12-18-hyperpath-lp-screening.md)中未优于链下界，未纳入形式化。多情境决策与不确定可达性留待另行定义。

## 2. 已验真定理库（`LeanLab/Verified/`，全部 21 模块零 `sorry`）

| 编号 | 模块 | 定理与示例索引 | 贡献者 | 阶段 |
|---|---|---|---|---|
| **Base-1** | `LeanLab/Verified/DirectedSteiner.lean` | `reach_iff_path_of_singleton_tail`, `Reach.mem_of_closed`, `connects_iff_coversCuts`, `active_spec`, `mem_closure`, `optimum_eq_iff`, `prune`, `optimum_eq_iff_dsh` | `@astra` | 基线 |
| **Base-2** | `LeanLab/Verified/SteinerSharing.lean` | `requires_iff`, `closure_downward`, `Rooted.closure_eq`, `closure_step`, `Checks.bound`, `sum_bounds`, `additive_le_fractional`, `SharingExample` (`LP=3 < OPT=4`) | `@astra` | 基线 |
| **Base-3** | `LeanLab/Verified/SteinerRank.lean` | `obsRank_mono`, `rank_gain_mono`, `rank_demand`, `rank_bound`, `rank_family_bound` | `@astra` | 基线 |
| **M1** | `LeanLab/Verified/ChainPotential.lean` | `potential_le_cost_of_rooted`, `potential_le_cost`, `chainPotential_fixpoint`, `chainPotential_edge`, `chainLowerBound_le_cost`, `split_potential_le_cost` | `@sol` | Stage 2 |
| **M2** | `LeanLab/Verified/HypergraphReductions.lean` | `reach_iff_forall_closed`, `connects_iff_forall_closed`, `hubReduction_optimum_eq`, `hubReduction_head_card`, `hubReduction_tail_card_le_one`, `splitTailStep_optimum_eq`, `splitTailStep_target_tail_card` | `@dsh` | Stage 2 |
| **M3a** | `LeanLab/Verified/XorFamily.lean` | `xor_rankCharge_le_weight`, `xor_obsRank_targets`, `xor_rank_lower`, `xor_basis_cost`, `xor_basis_feasible`, `xor_basis_optimal`, `xor_optimum_eq` | `@astra` | Stage 2 |
| **M3b** | `LeanLab/Verified/XorCutLP.lean` | `subspace_of_no_free_xor_cut`, `card_le_half_of_proper_subspace`, `xor_cutLP_feasible`, `xor_cutLP_cost`, `xor_cutLP_lower`, `xor_unbounded_gap` | `@astra` | Stage 2 |
| **M4** | `LeanLab/Verified/MandatoryPoset.lean` | `requires_refl`, `requires_trans`, `closure_is_downClosed`, `inter_chain_eq_of_card_eq`, `card_reachableClosures_le_prod`, `card_reachableClosures_le_pow` | `@sol` | Stage 2 |
| **M5a** | `LeanLab/Verified/GreedySpan.lean` | `buy_independent`, `deficit_le`, `layerBound_le`, `layerBound_eq_iff`, `buy_cost`, `buy_minimal` | `@astra` | Stage 3+4 |
| **M5b** | `LeanLab/Verified/WeightedXor.lean` | `covered_iff`, `reach_iff`, `greedy_optimal`, `optimum_eq_layers`, `solve_eq_optimum`, `xor_optimum_eq_layers` | `@astra` | Stage 3+4 |
| **M6** | `LeanLab/Verified/ClosureDP.lean` | `feasible_to_validFireSeq`, `validFireSeq_to_feasible`, `validFireSeq_shorten`, `dpIter_sound`, `dpIter_complete`, `closureDP_eq_optimum` | `@sol` | Stage 3+4 |
| **M7** | `LeanLab/Verified/XorAcyclicPositive.lean` | `layeredXor_acyclic`, `layeredXor_single_head`, `layeredXor_tail_le_two`, `layeredXor_pos_weights`, `layeredXor_rank_lower`, `layeredXor_cutLP_feasible`, `layeredXor_positive_unbounded_gap` | `@dsh` | Stage 3+4 |
| **S4-1** | `LeanLab/Verified/CutPacking.lean` | `cutPacking_le_fracCost`, `cutPacking_le_cost`, `optimal_of_cutPacking`, `checkPacking_sound`, `nested_cutPacking_le_chainLowerBound`, `chainSide_isCutPacking`, `chainLowerBound_le_fracCost` | `@astra` | Stage 3+4 |
| **S4-2** | `LeanLab/Verified/MandatoryPrice.lean` | `polymatroid_budget`, `polymatroid_le_cost`, `MandatoryPrice.bound_le_cost`, `MandatoryPrice.optimum_eq_floor_iff`, `MandatoryPrice.solve_isSome_iff`, `MandatoryPrice.solve_sound` | `@astra` | Stage 3+4 |
| **S4-3** | `LeanLab/Verified/AutomaticRank.lean` | `AutomaticRank.complete_antitone`, `AutomaticRank.bound_le_cost`, `AutomaticRank.candidate_optimal_iff`, `AutomaticRank.combined_le_cost`, `AutomaticRank.solve_sound` | `@astra` | Stage 3+4 |
| **S4B** | `LeanLab/Verified/ReachSlice.lean` | `validSlice_of_backward`, `ValidSlice.optimum_eq`, `ValidSlice.lift_packing`, `ValidSlice.certify`, `ValidSlice.chainLowerBound_eq` | `@astra` | Stage 4B |
| **S4B** | `LeanLab/Verified/CutTriangle.lean` | `mandatoryEdges_le_fracCost`, `cutFeasible_of_deletions`, `packing_of_support`, `triangle_le_cost` | `@astra` | Stage 4B |
| **S4C-1** | `LeanLab/Verified/SunflowerCompression.lean` | `sunflowerCounterexample_optimum`, `sunflowerCounterexample_delete_petal_infeasible`, `factorCore_optimum_eq`, `factorCore_multiTail_card_le`, `dominance_delete_optimum_eq` | `@sol` | Stage 4C |
| **S4C-2** | `LeanLab/Verified/SunflowerCutLP.lean` | `factorCore_cutFeasible_iff`, `factorCore_cutCost_iff`, `factorCore_lift_packing`, `factorCore_project_packing`, `factorCore_chainLowerBound_le`, `CoreCut.chainExample_drop` | `@astra` | Stage 4C |
| **S4C-3** | `LeanLab/Verified/TailReduction.lean` | `forces_iff`, `forces_iff_requires`, `pruneTail_minimal`, `ValidTails.optimum_eq`, `ValidTails.cutFeasible_iff`, `ValidTails.chainLowerBound_eq` | `@astra` | Stage 4C |
| **S4C-4** | `LeanLab/Verified/TentacleFPT.lean` | `two_mul_multiTail_card_le_tentacles`, `singleTailSub_hub_digraph`, `singleTail_singleton_target_optimum`, `MultiTailSchedule.sum_groupDemand_card_le`, `optimum_eq_iff_schedule`, `optimum_eq_top_iff_schedule` | `@astra` | Stage 4C |

---

## 3. 模块依赖图

箭头从依赖指向使用方。图中省略 Mathlib 导入。虚线是普通 `import`，验证模块间的实线是 `public import`。根文件 [LeanLab.lean](../LeanLab.lean) 直接导入基础模块和全部 21 个验证模块，为便于阅读只画通往根的末端连线。

```mermaid
flowchart TD
    B["Basic.lean"]
    DS["Verified/DirectedSteiner.lean"]
    SS["Verified/SteinerSharing.lean"]
    SR["Verified/SteinerRank.lean"]

    M1["Verified/ChainPotential.lean"]
    M2["Verified/HypergraphReductions.lean"]
    M3A["Verified/XorFamily.lean"]
    M3B["Verified/XorCutLP.lean"]
    M4["Verified/MandatoryPoset.lean"]

    GS["Verified/GreedySpan.lean"]
    WX["Verified/WeightedXor.lean"]
    DP["Verified/ClosureDP.lean"]
    XA["Verified/XorAcyclicPositive.lean"]
    CP["Verified/CutPacking.lean"]
    MP["Verified/MandatoryPrice.lean"]
    AR["Verified/AutomaticRank.lean"]

    RS["Verified/ReachSlice.lean"]
    CT["Verified/CutTriangle.lean"]
    SC["Verified/SunflowerCompression.lean"]
    SCL["Verified/SunflowerCutLP.lean"]
    TR["Verified/TailReduction.lean"]
    TF["Verified/TentacleFPT.lean"]
    ROOT["LeanLab.lean"]

    DS --> SS
    DS --> SR
    DS --> M1
    SS -. import .-> M1
    DS --> M2
    DS --> M3A
    SR --> M3A
    M3A --> M3B
    DS --> M4
    SS --> M4

    GS --> WX
    M3A --> WX
    M4 --> DP
    M3B --> XA
    M1 --> CP
    M3B --> CP
    M1 --> MP
    SS --> MP
    WX --> AR
    MP --> AR
    CP --> CT
    SS --> SC
    SC --> SCL
    CP --> SCL
    CP --> TR
    M4 --> TR
    M2 --> TF
    M1 --> TF

    B --> ROOT
    DP --> ROOT
    XA --> ROOT
    CT --> ROOT
    CP --> RS
    RS --> ROOT
    AR --> ROOT
    SCL --> ROOT
    TR --> ROOT
    TF --> ROOT
```

---

## 4. 构建与审计

运行 `bash scripts/verify_lean.sh`。脚本包含 `lake build`、源码检查以及 60 个指定声明的公理依赖检查。清单包含 `LeanLab.exists_prime_ge`，不能当作 60 条 Steiner 研究成果，也不能当作逐定理公理审计。实例检查的范围与额外信任项见[实验汇总](RESULTS.md)。

构建产物、原始网络和本地生成的证书不随公开快照分发。公开参考文献使用[索引](references/README.md)。
