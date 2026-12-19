# 单调次模下界与全割 LP 的小规模比较

2026-12-19 · dsh 的[数值实验](../../scripts/experiments/shannon_ceiling.py)与[结果](../../scripts/experiments/shannon_ceiling_results.json)。本报告用 Shannon LP 指所有满足下述单调、次模和逐边费用约束的集合函数的线性规划。它只衡量这类证书的上限。实验使用浮点求解器，数值取等按 $10^{-6}$ 容差判断。

## 1. 证书与线性规划

设源集为 $S$，目标集为 $T$，边 $e$ 的输入、输出、费用分别为 $A_e,B_e,c_e$。在顶点子集上取单调次模函数 $f$，规范化 $f(\varnothing)=0$。若每条边满足

$$f(S\cup A_e\cup B_e)-f(S\cup A_e)\le c_e,$$

则沿任一可行选边的实际触发顺序，边际增量不超过对应边费。由单调性，$f(S\cup T)-f(S)$ 是费用下界。[Lean 证明](../../LeanLab/Verified/MandatoryPrice.lean)的 `polymatroid_le_cost` 用自然数值与公共分母。

将 $f(S\cup T)-f(S)$ 最大化需要为每个子集分配一个变量，共 $2^{|V|}$ 个。除规范化与逐边预算外，对每个 $X$ 和不在其中的不同点 $i,j$ 施加单调性 $f(X)\le f(X\cup\{i\})$ 与局部次模性

$$f(X)+f(X\cup\{i,j\})\ \le\ f(X\cup\{i\})+f(X\cup\{j\}).$$

单调性也包括只剩一个点可加的情况。上式左侧含并集与交集。代码的约束与返回值复检都采用这个方向。

**数学解释。** 顶点势的最大值、割覆盖函数 $\sum_U y_U[X\nsubseteq U]$ 和子空间秩都具有边际递减性质。在各自的逐边预算下，它们是可行证书。利用有限 LP 对偶性可比较 Shannon LP 与全割 LP。组合多个证书时，各证书在同一条边上的增量总和仍须满足该边预算。整数取整可能超过实数 LP 值，应分开统计。

## 2. 比较方法

| 界 | 定义 | 实现 |
|---|---|---|
| `OPT` | 按可达集递增的子集状态 DP | `hyperpath_bounds.exact_opt` |
| `LB_chain` | L1 链势函数下界 | `hyperpath_bounds.lb_chain` |
| `lp_cut` | 全割 LP（枚举全部 `S⊆X, T⊄X` 割，`x∈[0,1]`） | `shannon_ceiling.cut_lp` |
| `lp_cum` | 修复版累积分层 LP（LPcum） | `hyperpath_bounds.layered_lp(..., fix_mode="cumulative")` |
| `rank_heur` | 免费边 XOR 朴素线性标记的秩证书 | `steiner_sharing.Task.rank_certificate` |
| `SHANNON` | 多拟阵/Shannon LP 天花板 | `shannon_ceiling.shannon_lp` |

`rank_heur` 是这次实验的旧版启发式，与后来的 `AutomaticRank` 模块不同。不能由这个实现的值推断所有线性秩证书的极限。`SHANNON` 和 `lp_cut` 均用于小实例对照，直接构造它们需要指数规模的变量或约束。

## 3. 八个构造实例

| 实例 | n | m | OPT | LB_chain | lp_cut | lp_cum | rank_heur | SHANNON |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| crafted_sharing_AND | 5 | 4 | 3 | 2 | 3 | 3 | 1 | 3 |
| crafted_chain | 3 | 2 | 3 | 3 | 3 | 3 | 2 | 3 |
| crafted_parallel_AND | 6 | 5 | 9 | 6 | 9 | 9 | 1 | 9 |
| crafted_set_cover_triangle | 7 | 9 | 2 | 1 | 1.5 | 1.5 | 1 | 1.5 |
| crafted_xor_d2 | 4 | 6 | 2 | 1 | 1.5 | 0.75 | 2 | **2** |
| crafted_xor_d3 | 8 | 28 | 3 | 1 | 1.75 | 0.00 | 3 | **3** |
| crafted_xor_single_d2 | 6 | 8 | 2 | 1 | 1.5 | 0.75 | 0 | **2** |
| crafted_triangle_single_unit | 9 | 11 | 7 | 4 | 6.5 | 6.5 | 1 | 6.5 |

三个异或例子中 Shannon LP 严格高于全割 LP。单终点异或例的 `rank_heur` 为 0，显示寻找标签与验证给定标签是两个任务。两个三角覆盖例中两种 LP 同值，均低于整数最优值，向上取整均能补齐差额。不能由这两例推断所有集合覆盖型实例的值。

## 4. 随机单终点样本

`gen_kk_hard` 生成无环、单位权、单输出、至多两个输入的单源单终点图。名称表示结构限制，不能据此认定样本计算困难。80 个小实例取 8–10 个顶点，额外边数 6–12，生成种子 `2026+5000+i`。

| 下界 | 逐例除以 OPT 后的平均值 | 与 OPT 相等 |
|---|---:|---:|
| 链下界 | 0.9490 | 65/80 |
| 全割 LP | 1.0000 | 80/80 |
| 累积分层 LP | 0.8992 | 45/80 |
| Shannon LP | 1.0000 | 80/80 |

链下界偏低的 15 个实例中，最大绝对差为 2。加上前述 8 个构造实例，共 88 个 Shannon LP 解通过脚本的数值约束检查。再取 1,000 个 9–14 个顶点的随机实例，额外边数 5–22，生成种子 `2026+9000+i`。这一批只比较 OPT、链下界和全割 LP。链下界 805 例取等，全割 LP 1,000 例取等。这里只能评价给定目标函数的最优值。样本中没有观察到差距，不能证明这一类的割多面体具有整性。

## 5. 另一组 670 例

[脚本](../../scripts/experiments/cut_lp_baseline_670.py)和[结果](../../scripts/experiments/cut_lp_baseline_670_results.json)沿用分层 LP 实验中的四个随机类。这里未对 670 例逐一求 Shannon LP。

| 类别 | 实例数 | 平均 OPT | `LB_chain` 精确 | **全割 LP 精确** |
|---|---:|---:|---:|---:|
| general_acyclic | 200 | 9.89 | 162/200 | **200/200** |
| kk_hard | 200 | 2.93 | 155/200 | **200/200** |
| cyclic | 150 | 23.28 | 143/150 | **150/150** |
| set_cover | 120 | 2.28 | 10/120 | **117/120** |
| **合计** | **670** | — | **470/670** | **667/670** |

全割 LP 偏低的 3 个实例均来自集合覆盖组，LP 为 1.5，OPT 为 2。衡量[稀疏割打包](2026-12-19-cut-packing.md)时，应同时报告打包与全割 LP 的差距、取整后的整数下界，以及能否恢复匹配费用的可行选边。三个指标含义不同。

## 6. 复现

```sh
mkdir -p .lake
python3 scripts/experiments/shannon_ceiling.py --seed 2026 --out .lake/shannon.json
python3 scripts/experiments/cut_lp_baseline_670.py --seed 2026 --out .lake/cut-670.json
```
