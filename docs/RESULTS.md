# 有向超图 Steiner 问题的研究进展

截至 2026-12-21，项目研究两个问题。**Q1** 关注如何避免枚举全部割，快速得到可核验的费用下界，以及何时能超过全割 LP。**Q2** 关注哪些共享结构允许多项式时间精确求解。

- **Q1 有两种不同的进展。** 在可行实例上，把割的源侧限制成一条包含链，最好的打包值恰为链下界。放开这个限制可以改善下界，但任何割打包仍受全割 LP 限制。另一条路线用线性秩，在特定异或族上达到整数最优值，并严格超过全割 LP（维数至少为 2）。
- **Q2 有特例与状态数界。** 全空间异或目标可归结为最小权基。必需关系有小链覆盖时，可达状态较少。项目尚无一般共享结构的可解性分类。
- **实验范围有限。** 在两张单位权网络上，对 4,834 个可达终点分别求解，最终每例的上下界都相等。其中 3,149 个目标只用每个方案都必须选的边就能到达。不能据此估计一般实例的难度或算法成功率。

下文用 **[L]** 标记仓库中的 Lean 定理，**[L\*]** 标记依赖编译执行的实例检查，**[E]** 标记实验观察，**[P]** 标记未形式化的推论，**[文献]** 标记外部结果。

## 1. 计算的费用是什么

给定有限超边集 $E$、非负整数费用 $c_e$、源点集 $S$ 和终点集 $T$。选边 $F$ 后，从 $S$ 出发，只要一条选中边的全部输入 $A_e$ 已可达，就把全部输出 $B_e$ 加入可达集。取最小闭包，排除没有起点的循环自证。目标为

$$\mathrm{OPT}=\min\left\{\sum_{e\in F}c_e:\ F\subseteq E,\ T\subseteq\mathrm{cl}_F(S)\right\}.$$

同一条边可以供多个终点使用，费用只计一次。**[L]** [DirectedSteiner](../LeanLab/Verified/DirectedSteiner.lean) 的 `connects_iff_coversCuts` 给出割刻画。可行选边可能包含从未触发的边。当 $S\cap T=\varnothing$ 时，`optimum_eq_iff_dsh` 证明删去冗余边后，最优值与要求选中边都能依序触发、终点都由边产生的 DSH 一致。

算术张量几何（ATG）启发了共享标签的思路。现有证明用有限维线性代数和集合函数，没有调用 ATG 的渐近价格定理。多源需求组、情境事后揭示、反应失败和两阶段决策均超出现有模型。

## 2. 复杂度与割的定义

- **[文献]** 即使只有一个终点、无环、单位权、每条边一个输出且至多两个输入，最短超路径的优化问题仍为 NP 难，相应预算判定问题为 NP 完全。见 [Krieger 与 Kececioglu，§2](https://par.nsf.gov/servlets/purl/10530392)。
- **[文献]** [Gallo 等，§4、§7](https://doi.org/10.1016/0166-218X%2893%2990045-P) 讨论的割集要求**整个头集**在源侧之外。本项目只要求**至少一个输出**在源侧之外。多头时不能直接把该文的一般最小割结论移用到这里。
- **[P]** 本项目的全割 LP 分离可直接从[顶点覆盖](https://algoparc.ics.hawaii.edu/~nodari/teaching/f15/Notes/Topic-24.html)归约。给定无向图和预算 $k\ge0$，加源 $s$ 与汇 $t$。对每个顶点 $v$ 放容量 $1/(k+1)$ 的边 $s\to v$，对每条无向边 $uv$ 放容量 1 的超边 $\{u,v\}\to t$。割容量小于 1，当且仅当放到汇侧的原顶点覆盖每条无向边且至多有 $k$ 个。因此即使单头，找违反约束的割也是 NP 难的。检查给定打包只需检查列出的割和逐边预算。

## 3. Q1 的下界与分离

### 3.1 割打包能达到什么值 [L]

割的源侧 $X$ 满足 $S\subseteq X$ 且 $T\nsubseteq X$。边 $e$ 跨出 $X$ 当且仅当 $A_e\subseteq X$ 且 $B_e\nsubseteq X$。全割 LP 最小化 $\sum_e c_ex_e$，对每个这样的 $X$ 要求跨出边的非负分数 $x_e$ 之和至少为 1。若 $x_e>1$，截为 1 仍然可行且费用不增。对有限个割赋非负有理价格 $y_X$，若每条边跨出的割总价不超过 $c_e$，就得到打包下界。

链势从源点为 0、其余点为全部边费之和开始。对每个 $v\in B_e$，反复用 $c_e+\max_{u\in A_e}d(u)$ 降低 $d(v)$，空输入的最大值取 0。稳定后取 $D=\max_{t\in T}d(t)$，空目标取 0。在可行实例上有

$$D=\max_{\text{源侧两两按包含可比的打包}}\sum_X y_X
\ \le\ \mathrm{LP}_{\rm cut}\ \le\ \mathrm{OPT}.$$

[ChainPotential](../LeanLab/Verified/ChainPotential.lean) 计算 $D$。[CutPacking](../LeanLab/Verified/CutPacking.lean) 的 `nested_cutPacking_le_chainLowerBound` 给出上界，`chainSide_mono` 和 `chainSide_isCutPacking` 给出取等构造。这里要求两两可比，一般的层状族还允许不相交集合。要通过割打包超过 $D$，至少需要两个不可比的正价割。反之，选取不可比割不保证有改进。

`checkPacking_sound` 核验给出的打包，`cutPacking_le_fracCost` 比较打包与分数解。实现用公共分母表示有理数。整数费用允许把打包值向上取整来界定 OPT。**只有取整前就与可行费用相等，才可由这对证书直接推出 LP 与 OPT 相等。** 构造稀疏打包的 Python 启发式没有已证的最坏情形近似比。

**[P] 一个小例子。** 取三条单位费边 $s\to a$、$s\to b$、$\{a,b\}\to t$。链下界为 2，三条边都必需，所以 OPT 为 3。取源侧 $\{s,a\}$、$\{s,b\}$、$\{s,a,b\}$，每个割只向不同的一条边扣费 1。总价 3，前两个源侧不可比。这里用必需边就能直接算出答案，例子只用于展示割之间的关系。

### 3.2 超过全割 LP 的例子 [L]

| 实例 | 证据与结论 |
|---|---|
| [三终点小例](../LeanLab/Verified/SteinerSharing.lean) | `SharingExample` 的联合状态表给出 4，整数最优值为 4，全割 LP 为 3。小例只说明严格不等可以发生。 |
| [异或族](../LeanLab/Verified/XorFamily.lean) 与[割 LP](../LeanLab/Verified/XorCutLP.lean) | 在 $\mathbb F_2^d$ 上，源点为零，所有非零向量为终点。买入一个非零向量费用 1，二元求和免费。对 $d\ge1$，秩下界与 OPT 均为 $d$，全割 LP 恰为 $2-2^{1-d}$。$d=1$ 时相等，$d\ge2$ 时严格分离。该族的比值为 $\Theta(\log \lvert V\rvert)$。 |
| [分层异或族](../LeanLab/Verified/XorAcyclicPositive.lean) | 令 $d=k+1$，有 $d\,2^d$ 个顶点。无环、单头、至多两个输入。购入费 $M$ 为辅助边数加 1，辅助边费为 1。秩给出整数费用至少 $dM$，分数可行解费用小于 $3M$，因此比值大于 $d/3$。这是正权构造，未给出两个最优值的精确公式。 |

### 3.3 证书的适用条件

**[L]** [MandatoryPrice](../LeanLab/Verified/MandatoryPrice.lean) 的 `polymatroid_le_cost` 使用标准的边际递减论证。若自然数值函数 $f$ 单调次模，且每条边满足 $f(S\cup A_e\cup B_e)-f(S\cup A_e)\le q c_e$，则 $f(S\cup T)-f(S)\le q\,\mathrm{OPT}$（可行实例，正整数缩放 $q$）。[SteinerRank](../LeanLab/Verified/SteinerRank.lean) 给出子空间秩的逐边预算检查。`sum_bounds` 与 `split_potential_le_cost` 允许按边拆分预算。[AutomaticRank](../LeanLab/Verified/AutomaticRank.lean) 证明特定自动构造的下界有效，以及成功返回时方案最优。

**[P]** 取顶点势的最大值、割覆盖函数或子空间和的维数，均可解释为上述集合函数。仓库分开证明这些下界。逐边核验给定证书不保证能高效找到最强证书。直接给所有子集分配变量的 Shannon LP 规模仍是指数级。

## 4. Q2 的精确求解范围

| 结构或步骤 | 已证明的内容 [L] | 适用边界 |
|---|---|---|
| [GreedySpan](../LeanLab/Verified/GreedySpan.lean) 与 [WeightedXor](../LeanLab/Verified/WeightedXor.lean) | 免费求和闭包、全空间目标、给定可购向量与任意非负整数报价下，`solve_eq_optimum` 给出精确值。可张成时有价格分层秩公式。 | 归结为经典最小权基。目标改成真子空间时该证明不再适用。显式列出全部向量已经有 $2^d$ 项。 |
| [MandatoryPoset](../LeanLab/Verified/MandatoryPoset.lean) 与 [ClosureDP](../LeanLab/Verified/ClosureDP.lean) | 设全边闭包大小为 $n$，其必需预序有 $w$ 条链覆盖。可达闭包数至多 $\prod_i(\lvert C_i\rvert+1)\le(n+1)^w$。`closureDP_eq_optimum` 证明 DP 正确。 | **[P]** 从源集前向生成不同状态并在状态图求最短路，固定 $w$ 时为多项式时间。Lean 参考实现枚举幂集，未证明运行时间。 |
| 必需点计价 | `optimum_eq_floor_iff` 判定必需费用下界何时取等，条件是只用紧边能到达全部终点。 | 只判定这一个下界。 |
| [HypergraphReductions](../LeanLab/Verified/HypergraphReductions.lean) | 封闭集刻画、枢纽替换、用零费辅助边合并两个输入的一步变换。后两者保持 OPT。 | 没有形式化树宽算法或复杂度归约。 |
| [ReachSlice](../LeanLab/Verified/ReachSlice.lean) | 满足 `ValidSlice` 的裁剪保持 OPT 与全割 LP，可行时也保持 $D$。割证书可提升回原图。 | 裁剪可减少实际规模，未给出最坏规模改进。 |
| [CutTriangle](../LeanLab/Verified/CutTriangle.lean) | `mandatoryEdges_le_fracCost` 证明必选边集本身可行时，任意非负权下全割 LP 等于 OPT；`cutFeasible_of_deletions` 与 `triangle_le_cost` 由单边删除与三割交互认证半整数解与严格整性间隙。 | 必选边条件解释了单位权样本中的 3,149 个目标，但不覆盖其余 532 个非平凡目标。 |
| [SunflowerCompression](../LeanLab/Verified/SunflowerCompression.lean) 与 [SunflowerCutLP](../LeanLab/Verified/SunflowerCutLP.lean) | 给出直接删花瓣破坏可行性的反例（`sunflowerCounterexample_optimum` / `_delete_petal_infeasible`）；证明同头共核安全提核保持 OPT、全割 LP 与稀疏割打包（`factorCore_optimum_eq`、`factorCore_cutFeasible_iff`、`factorCore_lift_packing` / `_project_packing`），但链下界只平不升且可严格从 2 降至 1（`factorCore_chainLowerBound_le`、`CoreCut.chainExample_drop`）；证明基于必需前驱的整边支配删除保持 OPT（`dominance_delete_optimum_eq`）。 | 属于局部等价归约，不改善全割 LP 整性间隙；压缩前链下界仍值得保留。 |
| [TailReduction](../LeanLab/Verified/TailReduction.lean) | 基于 `Forces` 给出含环安全、可全图同步执行的顺序去冗余尾点算子 `pruneTail`，达到局部最小尾基数（`pruneTail_minimal`），同时保持可达性、OPT、全割 LP、稀疏割打包与链下界（`ValidTails.optimum_eq`、`_cutFeasible_iff`、`_chainLowerBound_eq`）。 | 保持原图所有可达闭包的启用条件，未改变边集拓扑或消去独立多尾输入。 |
| [TentacleFPT](../LeanLab/Verified/TentacleFPT.lean) | 单尾子问题经枢纽归约成为有向 Steiner 树，单目标可达时链下界精确（`singleTailSub_hub_digraph`、`singleTail_singleton_target_optimum`）；一般超图按多尾边触发序列做零重复计费精确分解（`optimum_eq_iff_schedule`、`optimum_eq_top_iff_schedule`），并证明 $2\lvert M\rvert\le\tau$ 与组需求总量 $\le\lvert T\rvert+\tau$。 | 仅形式化精确分解与参数界；调度枚举、一般多目标 DST 求解器及运行时间未形式化，仅适用于多尾边数很小的实例。 |

## 5. 实验结果 [E]

- [分层 LP](experiments/2026-12-18-hyperpath-lp-screening.md) 在 684 个主实例与 3,000 个小实例上均未超过链下界。这里没有一般支配性证明。
- [Shannon LP](experiments/2026-12-19-shannon-ceiling.md) 在 80 个随机小实例上与全割 LP、OPT 数值相等。另一组三角集合覆盖例中，两种 LP 都为 6.5，OPT 为 7，取整就可补齐。另测 670 个实例，全割 LP 在 667 个上达到 OPT。
- [稀疏割打包](experiments/2026-12-19-cut-packing.md) 在 1,000 个随机单终点实例上，逐例取多种规则的最好值后，与全割 LP 的比值平均约 99.87%，最低约 66.67%，994 例取等。
- [两张单位权网络](experiments/2026-12-19-real-networks.md) 有 4,834 个可达单终点，其中 1,837 个裁剪后仅一条边。基础流程有 4,829 例上下界相等。另 5 例中，4 例改善可行方案，1 例提高下界。最终全体的未取整打包值与可行费用一致。650 例链下界偏低，其中 532 例单靠必需边也无法到达。目标共享图和源点，不是独立网络样本。
- [随机权扰动实验](experiments/2026-12-19-random-weights.md) 在 650 个链下界偏低目标（含上述 532 个必选边不足目标）上测试 4 类合成正整数权 × 3 种子共 7,800 次，另加全部 4,834 目标 × 2 场景对照（合并去重 16,168 个组合）。最终全部 16,168 组合均由精确有理割打包与可行整数方案核验取等（原先依赖 HiGHS 的最后 7 行已补齐精确有理证书；116 次基版稀疏上升缺口全部落在该 532 个目标内）。结论仅针对抽样的合成整数权分布。
- [原图定向赋权反例](experiments/2026-12-19-cut-triangle.md) 保持 NCI-PID 原图、源集和目标 4785 不变，构造严格正整数费用得到全割 LP = 40 < OPT = 41（**[L\*]** 原图 Lean 检查，使用 `native_decide`）；同一赋权规则对任意正整数 $k\ge1$ 给出 $37+3k$ 与 $37+4k$（**[P]** 纸面证明）。这与随机样本取等相容，但排除了该图在任意正权下全割多面体都整的猜想。
- [安全压缩与低触手原型实测](experiments/2026-12-21-safe-compression.md)（含[形式化前审计](experiments/2026-12-21-sunflower-compression.md)）：2,000 个随机微型图（含环 1,832 个）迭代执行 `factorCore` 与 `Dominates` 保 OPT 2,000/2,000。在全部 4,834 个真实单位权目标上迭代至不动点，总边数降 23.0%、多尾边降 33.6%、触手数 $\tau$ 降 30.4%（532 硬核 $\tau$ 降 31.5%，中位 2,496 → 1,664），压缩后 OPT 4,834/4,834 精确一致；但硬核剩余多尾边中 83.5%（Reactome 97.4%）头集唯一，局部同头提核无法继续压缩。按 `TentacleFPT` 实现的调度原型在压缩后 $\lvert M\rvert\le8$ 的 3,566 个小实例上 3,566/3,566 精确匹配 OPT（16 核 2.6 s），但仅覆盖 532 硬核中的 39 个（7.3%），不能把低触手原型推广到硬核全集。

## 6. 验证范围

- **[L]** [验证脚本](../scripts/verify_lean.sh) 构建 LeanLab，扫描 `Verified/` 中的占位符与公理声明，并对清单中的 60 条声明运行 `#print axioms`（含基础示例 `LeanLab.exists_prime_ge`）。本次构建覆盖 21 个验证模块，清单输出只涉及 `propext`、`Classical.choice`、`Quot.sound`。脚本的允许列表还包含 `Lean.ofReduceBool` 和 `Lean.trustCompiler`，本次清单未用到这两项。清单没有逐条覆盖全部定理。
- **[L]** 实验记录另有 3 份裁剪图实例检查。**[L\*]** [3 份原图裁剪检查](experiments/2026-12-19-reach-slice.md) 与 [1 份原图间隙反例检查](experiments/2026-12-19-cut-triangle.md)（NCI-PID 目标 4785）使用 `native_decide`，额外信任编译执行。均为抽样，生成文件不随仓库分发。其余目标的证书用 Python 检查。原始数据转换与序列化未形式化。

## 7. 与已有工作的关系

**[文献]** 一般割 LP 的大间隙已有先例。普通有向 Steiner 树是本模型的子类，对每个终点分别应用最大流最小割，常用的逐终点流松弛等价于全割 LP。Li 与 Laekhanukit 已给出[关于顶点数的多项式级间隙下界](https://arxiv.org/abs/2110.13350)。[Friggstad、Könemann 与 Shadravan](https://arxiv.org/abs/1604.08132) 研究准二部有向图的对数**上界**。因此一般间隙不能写成对数阶。这里展示的是具体异或族上的秩证书与割 LP 的对照。

**[P]** 普通割的论证也需要检查前提。单条边 $\{a,b\}\to t$ 的跨出指示函数，在源侧 $\{s,a\}$、$\{s,b\}$ 上均为 0，在并集上为 1，在交集上为 0，违反次模不等式。这个例子只排除了直接套用该次模性假设。

项目可复用的部分是明确假设的 Lean 定理、证书检查器及配套实例。弱对偶、次模势函数归纳和拟阵贪心都是标准方法。对嵌套割刻画、异或构造与实现均不主张文献优先权。
