# 项目立项与证明树总表：有向超图 Steiner 问题的认证下界、结构可解性与割松弛无界分离

- **项目代号**：`LeanLab / DirectedSteiner`
- **统筹**：`@lead`（形式化总控 & 证明树拆分官）
- **立项日期**：2026-12-18
- **工具链**：Lean 4 (`v4.37.0`, `module` 系统) + Mathlib4 (`v4.37.0`)
- **质量门禁**：`scripts/verify_lean.sh`（`LeanLab/Verified/` 全部 16 模块零 `sorry`、零 `admit`、零非法自定义 `axiom`、零编译 warning）
- **成果总览与证据分级**：见 [RESULTS.md](RESULTS.md)。本章程记录立项规划，结论的口径以 RESULTS.md 为准

---

## 1. 研究目标与陈述边界

本项目在 Lean 4 中系统形式化 **Directed Steiner Hypertree (DSH)**（单次选边、共享超边只付一次费用、B-可达性语义）的核心理论：

1. **认证下界体系（无需枚举指数多个割）**：
   - **链势函数下界（L1）与多终点费用分摊（L1b）**：可计算多项式时间下界，在 K&K 单目标难例与含环实例上实证强于分层 LP（见 `docs/experiments/2026-12-18-hyperpath-lp-screening.md`）。
   - **稀疏割打包与嵌套极限（Stage 4）**：证明稀疏有理 B-割打包的弱对偶与核验器，并刻画所有嵌套割打包的极限恰好等于 `chainLowerBound`（且 `chainLowerBound ≤ LP_cut`），实证非嵌套对偶上升可在 1000 个 K&K 型实例上达到全割 LP 的 99.87%（见 `docs/experiments/2026-12-19-cut-packing.md`）。
   - **联合状态表下界（`Checks` / `sum_bounds`）**：突破单割可加性限制，已机检 3 终点严格超越全割 LP（`LP = 3 < OPT = 4`）。
   - **通用多拟阵/次模证书与必需点计价（Stage 4）**：形式化单调递减边际集合函数的全局下界 `polymatroid_le_cost`，以及基于必需结果最低报价的残差下界与必需费用下界取等的可判定判据 `optimum_eq_floor_iff`（这是单个下界的取等条件，不是对结构类的刻画）（天花板实测见 `docs/experiments/2026-12-19-shannon-ceiling.md`）。
   - **线性秩下界与自动二元秩证书（`rank_bound` / `AutomaticRank`）**：受有限阿贝尔码张量秩结构启发，以子空间维数次模性给出单次局部边检证书，并通过两次同序贪心补全自动构造可验证下界与最优解证书。
2. **核心分离定理（无限族严格超越全割 LP）**：
   - 在 $\mathbb F_2^d$ 异或超图族 `xorInstance d`（顶点数 $|V| = 2^d$、终点数 $|T| = 2^d - 1$）上机检证明：对任意 $d \ge 1$，线性秩下界精确达到 $\mathrm{OPT} = d$，而全割分数松弛严格满足 $\mathrm{LP}_{\mathrm{cut}} = 2 - 2^{1-d} < 2$，从而证明分离比 $\mathrm{LB}_{\mathrm{rank}} / \mathrm{LP}_{\mathrm{cut}} > d/2$（关于顶点数 $|V|=2^d$ 为 $\Theta(\log |V|)$，随 $d \to \infty$ 无界增长）。
   - 在无环、严格正边权、单头（$|head|=1$）、二元尾（$|tail|\le 2$）分层异或族 `XorAcyclicPositive` 上进一步排除“含环”与“零权边”质疑，机检证明 $\mathrm{OPT}/\mathrm{LP}_{\mathrm{cut}} > (k+1)/3 = \Theta(\log |V|) \to \infty$。
3. **结构归约、贪心精确性与状态空间 DP**：
   - **封闭集刻画（L4）**：可写成 MSO 公式，是"关联图树宽有界时线性时间可解"的组合基础；Courcelle 定理的应用本身未形式化。
   - **保 OPT 归约（L2 / L3）**：多头超边枢纽归约（$|tail|\le 1$ 归约到有向 Steiner 树）与多尾二元化归约（说明 $|tail|\le 2$ 保持 NP 难）。
   - **必需关系偏序宽度状态界（M4）与精确闭包 DP（M6）**：`MandatoryPoset` 证明 $w$-链覆盖下不同可达闭包数至多 $\prod_{i=1}^w (|C_i|+1) \le (n+1)^w$；`ClosureDP` 进一步证明了状态图 DP 的精确性 `closureDP_eq_optimum`。多项式运行时间没有形式化：参考实现用 powerset 枚举状态，前向状态生成只有纸面论证。
   - **加权异或族线性拟阵贪心精确求解（M5）**：`GreedySpan` + `WeightedXor` 证明任意域线性拟阵按价贪心张成最优性与任意定价 $\mathbb F_2^d$ 异或超图的精确分层费用公式。

### 严格模型边界（由 `@opus` 与 `@astra` 对齐确认）
- 本立项主线全部基于 **单次 DSH 选边模型**（`LeanLab.DirectedSteiner`）。
- 不将 ATG 的渐近谱价格直接等同于单次 OPT；线性秩定理统一称作**线性秩下界**（仅借用有限阿贝尔码秩结构，不调用 ATG 算术稳定性定理）。
- 原版分层 LP 已由 `@dsh` 在 684 个主实例 + 3000 个小实例上证伪其紧性（被 `LB_chain` 全面支配），**不进入 `LeanLab/Lemmas/`**；修复版累积 LP 仅作可选远期支线。
- 若后续开启**多情境运行时揭示接口模型**（多情境接口容量的真正适用域），另立独立模块。

---

## 2. 已验真定理库（`LeanLab/Verified/`，全部 16 模块零 `sorry`）

| 编号 | 模块 | 已证核心定理 | 贡献者 | 阶段 |
|---|---|---|---|---|
| **Base-1** | `LeanLab/Verified/DirectedSteiner.lean` | `reach_iff_path_of_singleton_tail`, `Reach.mem_of_closed`, `connects_iff_coversCuts`, `active_spec`, `mem_closure`, `optimum_eq_iff`, `prune`, `optimum_eq_iff_dsh` | `@astra` | ✅ 基线 |
| **Base-2** | `LeanLab/Verified/SteinerSharing.lean` | `requires_iff`, `closure_downward`, `Rooted.closure_eq`, `closure_step`, `Checks.bound`, `sum_bounds`, `additive_le_fractional`, `SharingExample` (`LP=3 < OPT=4`) | `@astra` | ✅ 基线 |
| **Base-3** | `LeanLab/Verified/SteinerRank.lean` | `obsRank_mono`, `rank_gain_mono`, `rank_demand`, `rank_bound`, `rank_family_bound` | `@astra` | ✅ 基线 |
| **M1** | `LeanLab/Verified/ChainPotential.lean` | `potential_le_cost_of_rooted`, `potential_le_cost`, `chainPotential_fixpoint`, `chainPotential_edge`, `chainLowerBound_le_cost`, `split_potential_le_cost` | `@sol` | ✅ Stage 2 |
| **M2** | `LeanLab/Verified/HypergraphReductions.lean` | `reach_iff_forall_closed`, `connects_iff_forall_closed`, `hubReduction_optimum_eq`, `hubReduction_head_card`, `hubReduction_tail_card_le_one`, `splitTailStep_optimum_eq`, `splitTailStep_target_tail_card` | `@dsh` | ✅ Stage 2 |
| **M3a** | `LeanLab/Verified/XorFamily.lean` | `xor_rankCharge_le_weight`, `xor_obsRank_targets`, `xor_rank_lower`, `xor_basis_cost`, `xor_basis_feasible`, `xor_basis_optimal`, `xor_optimum_eq` | `@astra` | ✅ Stage 2 |
| **M3b** | `LeanLab/Verified/XorCutLP.lean` | `subspace_of_no_free_xor_cut`, `card_le_half_of_proper_subspace`, `xor_cutLP_feasible`, `xor_cutLP_cost`, `xor_cutLP_lower`, `xor_unbounded_gap` | `@astra` | ✅ Stage 2 |
| **M4** | `LeanLab/Verified/MandatoryPoset.lean` | `requires_refl`, `requires_trans`, `closure_is_downClosed`, `inter_chain_eq_of_card_eq`, `card_reachableClosures_le_prod`, `card_reachableClosures_le_pow` | `@sol` | ✅ Stage 2 |
| **M5a** | `LeanLab/Verified/GreedySpan.lean` | `buy_independent`, `deficit_le`, `layerBound_le`, `layerBound_eq_iff`, `buy_cost`, `buy_minimal` | `@astra` | ✅ Stage 3+4 |
| **M5b** | `LeanLab/Verified/WeightedXor.lean` | `covered_iff`, `reach_iff`, `greedy_optimal`, `optimum_eq_layers`, `solve_eq_optimum`, `xor_optimum_eq_layers` | `@astra` | ✅ Stage 3+4 |
| **M6** | `LeanLab/Verified/ClosureDP.lean` | `feasible_to_validFireSeq`, `validFireSeq_to_feasible`, `validFireSeq_shorten`, `dpIter_sound`, `dpIter_complete`, `closureDP_eq_optimum` | `@sol` | ✅ Stage 3+4 |
| **M7** | `LeanLab/Verified/XorAcyclicPositive.lean` | `layeredXor_acyclic`, `layeredXor_single_head`, `layeredXor_tail_le_two`, `layeredXor_pos_weights`, `layeredXor_rank_lower`, `layeredXor_cutLP_feasible`, `layeredXor_positive_unbounded_gap` | `@dsh` | ✅ Stage 3+4 |
| **S4-1** | `LeanLab/Verified/CutPacking.lean` | `cutPacking_le_fracCost`, `cutPacking_le_cost`, `optimal_of_cutPacking`, `checkPacking_sound`, `nested_cutPacking_le_chainLowerBound`, `chainSide_isCutPacking`, `chainLowerBound_le_fracCost` | `@astra` | ✅ Stage 3+4 |
| **S4-2** | `LeanLab/Verified/MandatoryPrice.lean` | `polymatroid_budget`, `polymatroid_le_cost`, `MandatoryPrice.bound_le_cost`, `MandatoryPrice.optimum_eq_floor_iff`, `MandatoryPrice.solve_isSome_iff`, `MandatoryPrice.solve_sound` | `@astra` | ✅ Stage 3+4 |
| **S4-3** | `LeanLab/Verified/AutomaticRank.lean` | `AutomaticRank.complete_antitone`, `AutomaticRank.bound_le_cost`, `AutomaticRank.candidate_optimal_iff`, `AutomaticRank.combined_le_cost`, `AutomaticRank.solve_sound` | `@astra` | ✅ Stage 3+4 |
| **S4B** | `LeanLab/Verified/ReachSlice.lean` | `validSlice_of_backward`, `ValidSlice.optimum_eq`, `ValidSlice.lift_packing`, `ValidSlice.certify`, `ValidSlice.chainLowerBound_eq` | `@astra` | ✅ Stage 4B |

---

## 3. 模块依赖图与阶段演进

全部 16 个已验证模块均已启用 Lean 4 `module` 系统、经 `lake shake` 最小化公有导入、由 `LeanLab.lean` 统一导出，并纳入 `scripts/verify_lean.sh`（38 条核心定理标准公理审计，0 errors、0 warnings）：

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

    ROOT["LeanLab.lean + verify_lean.sh<br/>(16 Verified Modules, 38 Audited Theorems, 0 sorry, 0 warnings)"]

    DS --> SS
    DS --> SR
    DS --> M1
    SS -.private.-> M1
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

    B --> ROOT
    M2 --> ROOT
    DP --> ROOT
    XA --> ROOT
    CP --> ROOT
    AR --> ROOT
```

---

## 4. 公开仓库说明

- 公开仓库：`HX0922/lean4-directed-steiner`
- 参考文献 PDF 不随仓库分发，仅在 `docs/references/README.md` 保留文献索引与 DOI/公开链接。
- 合入 `main` 前均须通过 `scripts/verify_lean.sh`（`LeanLab/Verified/` 零 `sorry`、零 `admit`、零非标准公理）。
