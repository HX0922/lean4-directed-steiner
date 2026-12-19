# 研究成果总览：有向超图 Steiner 问题（截至 2026-12-19，`main` @ `97194b8`）

本文只陈述仓库中已有证据支持的结论，并为每条结论标注证据等级。凡未标注 [L] 的内容，都不是机检结论。

| 标记 | 含义 |
|---|---|
| **[L]** | Lean 4 机检定理，位于 `LeanLab/Verified/`，`#print axioms` 只依赖 `propext`、`Classical.choice`、`Quot.sound` |
| **[L\*]** | Lean 检查通过，但具体实例使用 `native_decide`，额外信任 Lean 编译执行 |
| **[E]** | 数值实验，有可复现脚本，未机检 |
| **[Lit]** | 文献已有结论，本仓库未形式化 |
| **[P]** | 纸面论证，尚未机检 |

---

## 1. 问题与模型

**有向 Steiner 超树（DSH）。** 给定有限顶点集 V、超边集 E（每条超边 e 有输入集 tail(e)、输出集 head(e) 和非负整数费用 c_e）、源点集 S 与终点集 T。对选中的边集 F ⊆ E，可达集是从 S 出发的最小闭包：一条超边只有在全部输入都已可达时才能触发，触发后得到全部输出（B-可达性）。问题是

$$\min_{F\subseteq E}\ \sum_{e\in F}c_e\quad\text{s.t.}\quad T\subseteq \mathrm{cl}_F(S).$$

同一条边被多个终点共用时只计费一次。Lean 定义见 `LeanLab/Verified/DirectedSteiner.lean`，可达性 `Reach` 是归纳定义，因此无起点的循环依赖不会被视为可达。

**研究问题。**
- **Q1：** 不枚举指数多个割，能否得到比割约束更紧、可在多项式时间内核验的下界？
- **Q2：** 哪些结构允许多项式时间精确求解？

**模型边界。**
- 全部结果针对单次选边模型。多情境、两阶段随机、在线等扩展都尚未开展。
- 算术张量几何（ATG）只提供了启发，主要是"共享标签"和线性秩的视角。ATG 的渐近谱价格、算术稳定性等定理没有进入任何结论。单次 DSH 的最优值是一次性整数量，而 ATG 的价格是渐近量，两者不能直接等同。

## 2. 已知复杂度边界 [Lit]

以下内容均引自 Krieger & Kececioglu (2023) 及其引用文献，本仓库未形式化：

- 共享边只付一次的最短超路径问题是 NP 完全的（Italiano & Nanni 1989）。即使限制为无环、单位权、|head| = 1、|tail| ≤ 2、单个终点，仍然是 NP 完全的。
- 除非 P = NP，不存在近似比为 (1 − o(1)) ln n 的多项式时间近似算法（Ausiello & Laura 2017 的综述）。
- 有向超图上的最小源—汇割是 NP 完全的（Gallo et al. 1993）。因此，全割 LP 的分离问题一般没有多项式算法。
- 所有超边都满足 |tail| = 1 时，单终点问题是多项式可解的。

由此可知，Q1 只能期望在某些实例族上严格更紧，Q2 只能给出若干带边界的可解类，不可能对一般实例给出完整答案。

## 3. Q1：不枚举割的下界

### 3.1 机检的下界定理 [L]

下表中，"有效"指对每个可行解 F，下界不超过 cost(F)。

| 定理 | 模块 | 内容 |
|---|---|---|
| `potential_le_cost`、`chainLowerBound_le_cost` | ChainPotential | 链势函数下界 LB_chain：顶点势函数 d 在源点上为 0，且对每条边满足 d(v) ≤ c_e + max_{u∈tail(e)} d(u)，则 d(t) ≤ cost(F)。`chainPotential` 是可计算的 D_max，`chainPotential_fixpoint` 证明了有限轮收敛 |
| `split_potential_le_cost` | ChainPotential | 多终点费用拆分（L1b）：把每条边的费用分给多个势函数，下界可以相加 |
| `rank_bound`、`rank_family_bound` | SteinerRank | 线性秩证书：给每个顶点一个子空间标签，逐边检查秩增量不超过费用，即可推出全局下界 |
| `Checks.bound`、`sum_bounds` | SteinerSharing | 联合状态表下界与共享预算组合。`SharingExample` 是一个三终点实例：分数割解的费用为 3，整数最优为 4 |
| `polymatroid_le_cost` | MandatoryPrice | 通用集合函数证书：f 单调、增量递减（`Diminishing`，即次模性的集合形式），且对每条边有 f(S∪tail∪head) − f(S∪tail) ≤ c_e（可带公共分母 `scale`），则 f(S∪T) − f(S) ≤ cost(F) |
| `cutPacking_le_cost`、`checkPacking_sound`、`optimal_of_cutPacking` | CutPacking | 割打包弱对偶，以及可执行的打包核验器。打包值等于某个可行解的费用时，该解即为最优 |
| `cutPacking_le_fracCost`、`chainLowerBound_le_fracCost` | CutPacking | 割打包和 LB_chain 都不超过任何全割 LP 分数解的费用 |
| `nested_cutPacking_le_chainLowerBound`、`chainSide_isCutPacking` | CutPacking | 两两嵌套的割打包，其值不超过 LB_chain；而 LB_chain 本身可以由一组嵌套割打包实现。合起来就是：**嵌套割打包能达到的最大值恰好等于 LB_chain**。所以要超过 LB_chain，必须使用非嵌套割 |
| `AutomaticRank.bound_le_cost`、`AutomaticRank.solve_sound` | AutomaticRank | 自动二元秩下界：取两次同序贪心补全的费用之差（一次从源点出发，一次免费给出全部必需结果）；附带最优解认证 |
| `MandatoryPrice.bound_le_cost` | MandatoryPrice | 基于必需结果最低报价的残差下界 |

**[P] 统一性说明：** LB_chain（取势函数最大值的集合函数）、割打包（覆盖函数）和线性秩，都可以写成满足 `polymatroid_le_cost` 前提的集合函数。这一点目前只有纸面论证，仓库里没有把它们形式化为 `polymatroid_le_cost` 的推论。

### 3.2 与全割 LP 的分离 [L]

| 定理 | 实例族 | 结论 |
|---|---|---|
| `xor_optimum_eq`、`xor_cutLP_feasible`、`xor_cutLP_lower`、`xor_unbounded_gap` | `xorInstance d`：顶点为 F₂^d，源点为 0，所有非零向量都是终点；从 0 买入单个向量的费用为 1，任意两个向量求和的边费用为 0 | OPT = d（由线性秩下界给出，并且可以达到），全割 LP 的精确值为 2 − 2^{1−d} < 2 |
| `layeredXor_positive_unbounded_gap` | (k+1) 层分层 XOR 族：无环、所有边权严格为正、单头、\|tail\| ≤ 2 | OPT / LP_cut > (k+1)/3 |

**口径：** 两个比值都随 d 或 k 无界增长。在这两个构造族上，比值约为 log|V| 的常数倍：`xorInstance d` 的顶点数为 2^d、边数约为 4^d；分层族的顶点数为 (k+1)·2^{k+1}。

**这不是新的间隙结论 [Lit]。** 割 LP 存在 Ω(log n) 的整性间隙是经典结论：把集合覆盖直接归约到 DSH（无环、|tail| = 1、单头、单位权），再结合 Lovász 1975 的集合覆盖 LP 间隙即可得到。在有向 Steiner 树这一子类上，割 LP 的间隙还可以超过对数量级，见 SIAM J. Comput. 2007 的 DOI 10.1137/S0097539704445718，以及 Friggstad–Reich arXiv:1604.08132。所以本节**不能**写成"B-割 LP 的间隙是 Θ(log n)"。可能新的部分只有构造本身：在 F₂^d 的线性构造上，线性秩证书恰好达到 OPT，而割 LP 小于 2。也就是说，这是一族多拟阵证书严格强于割 LP 的实例。集合覆盖族做不到这一点，在那里 Shannon LP 与割 LP 相等，都小于 OPT。

## 4. Q2：可精确求解的结构

| 结果 | 模块 | 已证明的内容 | 没有证明的内容 / 说明 |
|---|---|---|---|
| 线性拟阵贪心 | GreedySpan、WeightedXor | 任意定价的 F₂^d XOR 族，目标为全空间时，按价格贪心是最优的，并给出分层费用公式 `layerBound_eq_iff`；可执行求解器满足 `solve_eq_optimum` | 数学上就是经典的拟阵最小权基（Rado–Edmonds 贪心），价值在于形式化。只覆盖"目标是全空间"。若目标改为单个向量，问题等价于综合征译码（Berlekamp–McEliece–van Tilborg 1978），是 NP 难的 [Lit]，这一对应关系目前只有 [P] |
| 必需关系宽度 | MandatoryPoset、ClosureDP | `Requires` 预序被 w 条链覆盖时，可达闭包数 ≤ ∏(\|C_i\|+1) ≤ (n+1)^w；状态图 DP 精确，即 `closureDP_eq_optimum` | **运行时间没有形式化。** 参考实现用 powerset 枚举状态，本身是指数时间。"w 固定时多项式时间"需要从 S 出发做前向状态生成，这部分目前只有 [P] |
| 必需费用下界取等判据 | MandatoryPrice | `optimum_eq_floor_iff`：OPT 等于必需费用下界，当且仅当只用紧边就能到达全部终点。这个条件是可判定的 | 它是"某一个下界何时恰好取等"的判据，不是对结构类的刻画 |
| 封闭集刻画 | HypergraphReductions | `reach_iff_forall_closed`：v 可达，当且仅当每个包含 S 且对 F 封闭的集合都含 v | 由此可以写成 MSO 公式，再用 Courcelle 定理推出"关联图树宽有界时线性时间可解"。**Courcelle 这一步没有形式化**，目前只是 [P]/[Lit] |
| 保持 OPT 的归约 | HypergraphReductions | `hubReduction_optimum_eq`：多头超边换成枢纽点后 OPT 不变；当 \|tail\| ≤ 1 时，结果是一个有向图上的 Steiner 树实例。`splitTailStep_optimum_eq`：用一条零费用边合并两个输入，OPT 不变 | — |
| 裁剪预处理 | ReachSlice | 前向—后向裁剪保持 OPT（`ValidSlice.optimum_eq`）、全割 LP 和 LB_chain（`ValidSlice.chainLowerBound_eq`）；裁剪图上的割证书可以原价提升回原图（`ValidSlice.lift_packing`、`ValidSlice.certify`） | 预处理的正确性证明 |

## 5. 数值实验 [E]

各报告位于 `docs/experiments/`，脚本位于 `scripts/experiments/`。

1. **分层 LP 筛选**（`2026-12-18-hyperpath-lp-screening.md`）。在 684 个主实例和 3,000 个小实例上，原版分层 LP 从未超过 LB_chain，因此没有进行形式化。
2. **多拟阵（Shannon LP）天花板**（`2026-12-19-shannon-ceiling.md`）：
   - 80 个 K&K 型小实例（n = 8–10）：全割 LP、Shannon LP 与 OPT 在 80/80 个实例上相等；LB_chain 在 65/80 个实例上精确。
   - 三角集合覆盖实例：OPT = 7，全割 LP = Shannon LP = 6.5。这类间隙是任何多拟阵证书都消除不了的。
   - 670 个历史随机实例：全割 LP 在 667/670 个实例上精确。剩下的 3 个都是集合覆盖型实例。
   - **口径：** 这些随机族偏容易，对不同方法的区分度很低。
3. **非嵌套割对偶上升**（`2026-12-19-cut-packing.md`）。在 1,000 个 K&K 型随机实例上，几种选割规则取最大值后，平均达到全割 LP 的 99.87%，最低比值为 66.67%，在 994 个实例上与全割 LP 相等。**这个方法没有最坏情况保证。**
4. **真实反应网络**（`2026-12-19-real-networks.md`）：
   - **数据与协议：** 数据来自 K&K 公开的 NCI-PID（9,009 个顶点、8,455 条超边）和 Reactome（20,458 个顶点、11,802 条超边）超图。tail 取为反应物与正调控物的并，负调控忽略；源点是入度为 0 的顶点；**所有边都是单位权**。每个可达终点生成一个单终点实例，并裁剪到前向—后向双可达子图。
   - **结果：** 全部 4,834 个实例都满足 LB_pack = UB，其中 LB_pack 是非嵌套割打包下界，UB 是一个可行解的费用。因此每个实例的最优值都有证书，整个过程没有调用 ILP，16 进程并行用时 3.3 秒。有 5 个实例需要用"多割同时上升"才闭合。
   - **规模分布（读结论时必须一起看）：**
     - 1,837 个实例裁剪后只剩 1 条边（NCI-PID 504 个，Reactome 1,333 个）。
     - 在边数大于 1 的 2,997 个实例中，有 1,199 个的最优解用到了裁剪图中的全部边。
     - 有实际意义的是 **650 个 LB_chain 不紧的实例**，它们全部被非嵌套割打包闭合。其中 460 个裁剪后至少有 100 条边，并且 OPT 不超过边数的 8.5%。这些数字由逐实例明细（本地 `.lake/real_network_benchmark_full.json`）统计得到。
   - **适用范围：** 以上结论只针对单位权。在非均匀边权下，割 LP 是否仍然没有间隙，目前未知。
5. **真实网络证书的机检：**
   - [L] NCI-PID `target=236`、`1949` 和 Reactome `target=4872` 三份证书，由 `real_network_benchmark.py --emit-lean` 导出后经 Lean 检查，只依赖三条标准公理。
   - [L\*] NCI-PID `4368`、`3365` 和 Reactome `12775` 三份原图证书（`reach_slice_export.py`）使用了 `native_decide`，每份额外依赖 7 个编译计算假设。
   - 数据来源、原始文件到 JSON 的转换、JSON 到 Lean 的序列化，都在形式化边界之外。

## 6. 局限与未完成事项

1. **Q1：** 非嵌套割对偶上升是启发式方法，没有近似比保证。"真实网络上割 LP 没有间隙"是经验观察，原因尚未解释，也没有对应的定理。
2. **Q2：** 现有结果是一组可解特例和判据，不是完整刻画。多项式运行时间（闭包 DP 和树宽两条路线）都没有形式化。
3. **新意定位：** 依据 §7 的文献对照。检索只用了网络搜索和 arXiv、OpenAlex、Semantic Scholar 接口，没有查 MathSciNet，没有做 Google Scholar 全文检索，也没有查 2000 年以前的技术报告。所以在 "据检索未见先例" 的项上，定稿前还需要人工确认。
4. **复杂度结论**（§2）都引自文献，没有在 Lean 中给出归约。
5. **ATG** 只用于启发，见 §1。
6. **进行中的工作：** 真实网络随机权扰动实验（检验单位权假设的影响）尚未完成，本文不引用它的任何中间结果。多终点或多情境扩展（Stage 5）尚未开始。

## 7. 文献对照与新意定位

本节依据 closure 的核查报告（artifact `art-766729c2`）。下表"建议写法"一列是对外表述时应采用的说法。

| 结果 | 文献现状 | 建议写法 |
|---|---|---|
| 嵌套割打包恰好等于 LB_chain（`nested_cutPacking_le_chainLowerBound` 与 `chainSide_isCutPacking`） | 据检索没有找到同一命题。其中的构件 D_max 是经典的，即 Gallo et al. 1993 有向超图上取最大值的距离函数。经典的 uncrossing 理论说割 LP 存在 laminar 最优对偶，但它允许两两不相交的集合（比嵌套更宽），而且依赖割函数的次模性；B-割函数不是次模的，所以那套论证不适用。在普通有向图单终点的情形，K&K 2023 的定理 3、4 表明嵌套的距离割已经足以达到 OPT | 可以作为一个引理提出，写作"据我们所知未见此前陈述"，不写"首次"。需要引用 Gallo et al. 1993、K&K 2023、Wong 1984 |
| 多拟阵统一证书（`polymatroid_le_cost`） | 没有找到同名的统一陈述，但数学内容就是标准的次模势函数论证：利用边际递减，沿触发顺序做一步归纳 | 写作"把标准的次模势函数论证形式化为一条统一定理"。价值在于统一与机检，不主张数学上的新意 |
| 分离族（`xor_unbounded_gap`、`layeredXor_positive_unbounded_gap`） | Ω(log n) 的割 LP 间隙是经典结论，见 §3.2 | 只主张构造本身：一族实例，多拟阵（线性秩）证书达到 OPT，而割 LP 小于 2 |
