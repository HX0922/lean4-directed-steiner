# 有向超图上的 Steiner 问题

[Lean 源码](../LeanLab/Verified/DirectedSteiner.lean)采用 **B-可达性**。超边的尾集是必须同时满足的条件，头集是一次触发后同时获得的结果。已获得的顶点一直可用。不同终点可以共享同一条超边的结果，费用只付一次。

关于不枚举全部割的下界、线性码与可多项式求解的结构，见[共享费用下界与精确算法](SteinerSharing.md)。

## 先看一个反例

源集是 `{0}`，终点集是 `{1, 3}`。顶点 2 是允许使用的中间点。

| 边编号 | 尾集 | 头集 | 费用 |
| --- | --- | --- | ---: |
| 0 | {0} | {1, 2} | 3 |
| 1 | {1, 2} | {3} | 1 |
| 2 | {0} | {1} | 1 |

选边 1、2 花费 2。普通图投影中有路径 0 → 1 → 3，但边 1 还需要顶点 2，实际只能到达 0、1。选边 0、1 花费 4，恰好能覆盖全部终点。因为 3 只能由边 1 产生，2 只能由边 0 产生，所以 4 也是下界。源码末尾的三个 `example` 分别验证了投影反例、最优解以及删去边 0 后无解。

```lean
import LeanLab.Verified.DirectedSteiner

open LeanLab.DirectedSteiner

#eval demo.optimum  -- some 4
example : demo.Optimal {0, 1} := by
  rw [optimal_iff]
  decide
```

## 从数学定义到 Lean

`DirectedSteiner V E` 用 `Finset E` 列出可选边编号，`tail head : E → Finset V` 保存方向。这允许同端点的平行超边，也无需枚举整个顶点类型。空尾边无前提即可触发。费用取自然数，允许零费用。单根实例取源集 $S=\{r\}$。

给定所选边集 $F$，从 $S$ 开始计算最小闭包 $R_F$。只要 $e\in F$ 且 $\mathrm{tail}(e)\subseteq R_F$，就把 $\mathrm{head}(e)$ 加入 $R_F$。用归纳谓词 `Reach` 表达这个最小性，可以排除没有初始输入的循环依赖。问题是

$$
\min_{F\subseteq E}\ \sum_{e\in F}w_e
\quad\text{满足}\quad T\subseteq R_F .
$$

| Lean 名称 | 已验证的结论 |
| --- | --- |
| `reach_iff_path_of_singleton_tail` | 每条选中的边只有一个输入时，可达性等价于普通图投影的自反传递闭包。多头边的费用仍要合并计算。 |
| `connects_iff_coversCuts` | 所有终点可达，当且仅当每个包含源集且遗漏至少一个终点的集合都有选中的边跨出。 |
| `active_spec`、`mem_closure` | 每轮加入所有已满足前提的边。至多扫描 $\lvert F\rvert$ 轮就能得到可按顺序执行的边集，计算出的顶点集与 `Reach` 完全相符。 |
| `optimum_eq_iff`、`optimum_eq_top_iff` | 枚举器返回有限值 $n$ 当且仅当存在费用为 $n$ 的最优解。返回 $\top$ 当且仅当使用全部边也无法到达所有终点。枚举器检查 $2^{\lvert E\rvert}$ 个子集，仅适合小实例。 |
| `prune`、`optimum_eq_iff_dsh` | 当 $S\cap T=\varnothing$，删掉无法触发的边不会增加费用，并可得到满足下述 DSH 顺序要求的解。两个模型的最优值相同。 |

### 为什么区分源点和终点

这里的 `DSH` 要求所选边能逐条触发，且每个终点都出现在某条选中边的头集中。若 $S=T=\{r\}$ 且无边，闭包模型最优值为 0，严格的输出要求则无解。允许零权边时，最优解也可能含有多余的边，费用最小与按包含关系极小应分开定义。

### 怎样使用割条件

令 $x_e$ 是选边的 0–1 变量。对每个 $S\subseteq X$ 且 $T\nsubseteq X$ 的集合，添加约束

$$
\sum_{e:\ \mathrm{tail}(e)\subseteq X,\ \mathrm{head}(e)\nsubseteq X}x_e\ \ge 1 .
$$

若候选边集不可行，令 $X=R_F$ 就能直接得到一条被违反的约束。反过来，如果没有选中边跨出某个这样的 $X$，从源点出发的归纳推导就不可能离开 $X$。Lean 证明了这个组合等价性。整数规划求解器和复杂性结论不在本次形式化范围内。

## 文献与适用范围

- [Gallo、Longo、Pallottino、Nguyen，1993](https://www.sciencedirect.com/science/article/pii/0166218X9390045P) 系统讨论有向超图的连通性、路径和割。检索基础定义可用 *B-connectivity*。
- [Julien-Laferrière 等，2016](https://pmc.ncbi.nlm.nih.gov/articles/PMC4931573/) 的定义 3 和 *Directed Steiner Hypertree* 问题给出带顺序的多源多终点模型。论文按单头情形分析。命题 2 证明即使只有一个目标、只有一条多尾边，仍然 NP 困难。定理 2 以终点数和输入中所有多尾边的尾集大小之和为联合参数，给出了固定参数可解算法。
- [Krieger 与 Kececioglu，2023，第 3 节](https://par.nsf.gov/servlets/purl/10530392) 研究一般有向超图上的最短超路径，用割刻画单源单汇可达性，并给出整数规划与割平面算法。`connects_iff_coversCuts` 直接允许源集和终点集。
- [HYPPO，ICDE 2024](https://dsachar.net/publication/2024-icde-kss/2024-icde-kss.pdf) 在计算流水线中把任务表示为多输入、多输出的超边，按 B-可达性定义执行计划，研究如何共享中间结果以降低总代价。
- [Kurita 与 Mann，WALCOM 2026](https://doi.org/10.1007/978-981-95-7127-7_37) 在[预印本第 4 节](https://arxiv.org/abs/2507.07528)研究单头超图上按包含关系极小的 $S$–$T$ 超路径，给出多项式延迟枚举算法。枚举极小解与直接求最小费用是两个不同任务。
- 若关心的是给无向超边选择方向并提高根到终点的连通度，可读 [Király 与 Lau，2008](https://www.sciencedirect.com/science/article/pii/S0095895608000130)。若关心能否把每条超边缩成一条普通边来得到 Steiner 树，可读 [Hörsch 与 Szigeti，2024](https://pagesperso.g-scop.grenoble-inp.fr/~szigetiz/OCG/Steiner_appeared.pdf)。这两种模型各有额外的决策变量。
