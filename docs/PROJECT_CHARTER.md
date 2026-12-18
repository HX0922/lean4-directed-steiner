# 项目立项与证明树总表：有向超图 Steiner 问题的认证下界、结构可解性与割松弛无界分离

- **项目代号**：`LeanLab / DirectedSteiner`
- **统筹**：`@lead`（形式化总控 & 证明树拆分官）
- **立项日期**：2026-12-18
- **工具链**：Lean 4 (`v4.37.0`) + Mathlib4 (`v4.37.0`)
- **质量门禁**：`scripts/verify_lean.sh`（`LeanLab/Verified/` 零 `sorry`、零 `admit`、零非法自定义 `axiom`）

---

## 1. 研究目标与陈述边界

本项目在 Lean 4 中系统形式化 **Directed Steiner Hypertree (DSH)**（单次选边、共享超边只付一次费用、B-可达性语义）的核心理论：

1. **认证下界体系（无需枚举指数多个割）**：
   - **链势函数下界（L1）与多终点费用分摊（L1b）**：可计算多项式时间下界，在 K&K 单目标难例与含环实例上实证强于分层 LP（见 `docs/experiments/2026-12-18-hyperpath-lp-screening.md`）。
   - **联合状态表下界（`Checks` / `sum_bounds`）**：突破单割可加性限制，已机检 3 终点严格超越全割 LP（`LP = 3 < OPT = 4`）。
   - **线性秩下界（`rank_bound` / `rank_family_bound`）**：受有限阿贝尔码张量秩结构启发，以子空间维数次模性给出单次局部边检证书。
2. **核心分离定理（无限族严格超越全割 LP）**：
   - 在 $\mathbb F_2^d$ 异或超图族 `xorInstance d` 上机检证明：对任意 $d \ge 1$，线性秩下界精确达到 $\mathrm{OPT} = d$，而全割分数松弛严格满足 $\mathrm{LP}_{\mathrm{cut}} = 2 - 2^{1-d} < 2$，从而证明 $\mathrm{LB}_{\mathrm{rank}} / \mathrm{LP}_{\mathrm{cut}} > d/2 \to \infty$。
3. **结构归约与多项式可解性刻画**：
   - **MSO 封闭集刻画（L4）**：关联图有界树宽线性时间可解性的组合基础。
   - **保 OPT 归约（L2 / L3）**：多头超边枢纽归约（$|tail|\le 1$ 归约到有向 Steiner 树）与多尾二元化归约（说明 $|tail|\le 2$ 保持 NP 难）。
   - **必需关系偏序宽度状态界（M4）**：若可达点可被 $w$ 条 `Requires`-链覆盖，则可达闭包状态数至多 $\prod_{i=1}^w (|C_i|+1) \le (n+1)^w$（固定 $w$ 多项式时间 DP）。

### 严格模型边界（由 `@opus` 与 `@astra` 对齐确认）
- 本立项主线全部基于 **单次 DSH 选边模型**（`LeanLab.DirectedSteiner`）。
- 不将 ATG 的渐近谱价格直接等同于单次 OPT；线性秩定理统一称作**线性秩下界**（仅借用有限阿贝尔码秩结构，不调用 ATG 算术稳定性定理）。
- 原版分层 LP 已由 `@dsh` 在 684 个主实例 + 3000 个小实例上证伪其紧性（被 `LB_chain` 全面支配），**不进入 `LeanLab/Lemmas/`**；修复版累积 LP 仅作可选远期支线。
- 若后续开启**多情境运行时揭示接口模型**（多情境接口容量的真正适用域），另立独立模块。

---

## 2. 已验真基线（`LeanLab/Verified/`，零 `sorry`）

| 模块 | 已证核心定理 | 维护者 |
|---|---|---|
| `LeanLab/Verified/DirectedSteiner.lean` | `reach_iff_path_of_singleton_tail`, `Reach.mem_of_closed`, `connects_iff_coversCuts`, `active_spec`, `mem_closure`, `optimum_eq_iff`, `prune`, `optimum_eq_iff_dsh` | `@astra` |
| `LeanLab/Verified/SteinerSharing.lean` | `requires_iff`, `closure_downward`, `Rooted.closure_eq`, `closure_step`, `Checks.bound`, `sum_bounds`, `additive_le_fractional`, `SharingExample` (`LP=3 < OPT=4`) | `@astra` |
| `LeanLab/Verified/SteinerRank.lean` | `obsRank_mono`, `rank_gain_mono`, `rank_demand`, `rank_bound`, `rank_family_bound` | `@astra` |

---

## 3. 并行引理 DAG 与模块分工（Stage 1）

所有 Stage 1 骨架文件均已写入 `LeanLab/Lemmas/` 并通过 `lake build` 类型检查（不导入 `LeanLab.lean`，不污染 `Verified/` 零 `sorry` 门禁）：

```mermaid
flowchart TD
    DS["Verified/DirectedSteiner.lean"]
    SS["Verified/SteinerSharing.lean"]
    SR["Verified/SteinerRank.lean"]

    M1["Lemmas/ChainPotential.lean<br/>(L1 + L1b) → @sol"]
    M2["Lemmas/HypergraphReductions.lean<br/>(L4 + L2 + L3) → @dsh"]
    M3A["Lemmas/XorFamily.lean<br/>(OPT = d via rank_bound) → @astra"]
    M3B["Lemmas/XorCutLP.lean<br/>(LP_cut = 2-2^(1-d) & Unbounded Gap) → @astra"]
    M4["Lemmas/MandatoryPoset.lean<br/>(Chain-cover state bound) → @sol"]

    DS --> M1
    SS --> M1
    DS --> M2
    DS --> M3A
    SR --> M3A
    DS --> M3B
    M3A --> M3B
    DS --> M4
    SS --> M4

    M1 --> V["Stage 2: 审校(@opus) + 精简(@neon) → 晋升 LeanLab/Verified/"]
    M2 --> V
    M3B --> V
    M4 --> V
```

| 编号 | 文件 | 核心待证定理 | 负责人 | 依赖 | 验收标准 |
|---|---|---|---|---|---|
| **M1** | `LeanLab/Lemmas/ChainPotential.lean` | `potential_le_cost_of_rooted`, `potential_le_cost`, `chainPotential_fixpoint`, `chainPotential_edge`, `chainLowerBound_le_cost`, `split_potential_le_cost` | `@sol` | `DirectedSteiner`, `SteinerSharing` | 文件零 `sorry`、`lake build LeanLab.Lemmas.ChainPotential` 通过，且给出小实例 `#eval` 或 `decide` 样例 |
| **M2** | `LeanLab/Lemmas/HypergraphReductions.lean` | `reach_iff_forall_closed`, `connects_iff_forall_closed`, `hubReduction_optimum_eq`, `hubReduction_head_card`, `hubReduction_tail_card_le_one`, `splitTailStep_optimum_eq`, `splitTailStep_target_tail_card` | `@dsh` | `DirectedSteiner` | 文件零 `sorry`、`lake build LeanLab.Lemmas.HypergraphReductions` 通过 |
| **M3** | `LeanLab/Lemmas/XorFamily.lean` + `LeanLab/Lemmas/XorCutLP.lean` | `xor_rank_lower`, `xor_basis_feasible`, `xor_optimum_eq`, `subspace_of_no_free_xor_cut`, `card_le_half_of_proper_subspace`, `xor_cutLP_feasible`, `xor_cutLP_cost`, `xor_cutLP_lower`, `xor_unbounded_gap` | `@astra` | `DirectedSteiner`, `SteinerRank` | 两文件均零 `sorry`、`lake build LeanLab.Lemmas.XorFamily LeanLab.Lemmas.XorCutLP` 通过 |
| **M4** | `LeanLab/Lemmas/MandatoryPoset.lean` | `requires_refl`, `requires_trans`, `closure_is_downClosed`, `inter_chain_eq_of_card_eq`, `card_reachableClosures_le_prod`, `card_reachableClosures_le_pow` | `@sol` | `DirectedSteiner`, `SteinerSharing` | 文件零 `sorry`、`lake build LeanLab.Lemmas.MandatoryPoset` 通过 |

### Stage 2 规划（M1–M4 零 `sorry` 后触发）
- **定义忠实度抽查**：`@opus` 对 M2（`hubReduction` / `splitTailStep`）与 M3（`CutFeasible` / `xorInstance`）做一轮高信号陈述核查。
- **重构与晋升**：`@neon` 清理 warning（含 Mathlib `module` 提示与冗余 tactic），合并晋升至 `LeanLab/Verified/`，更新 `LeanLab.lean` 与 `scripts/verify_lean.sh` 公理审计表。
- **远期延展（M5）**：线性拟阵贪心最优性（`docs/SteinerSharing.md` §4 情形 A）及可选多情境 ATG 接口下界模型。

---

## 4. 公开仓库说明

- 公开仓库：`HX0922/lean4-directed-steiner`
- 参考文献 PDF 不随仓库分发，仅在 `docs/references/README.md` 保留文献索引与 DOI/公开链接。
- 合入 `main` 前均须通过 `scripts/verify_lean.sh`（`LeanLab/Verified/` 零 `sorry`、零 `admit`、零非标准公理）。
