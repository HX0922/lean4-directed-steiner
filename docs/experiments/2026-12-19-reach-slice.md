# 从裁剪图的证书证明原图最优

[ReachSlice.lean](../../LeanLab/Verified/ReachSlice.lean) 处理一次选边的有向超图。目标是用小图的证书回答原图的问题，尤其要排除被丢弃的某条边在原图上提供更便宜方案的可能。

## 只需验证局部条件

设保留边集为 $K\subseteq E$，原图中边 $e$ 的输入输出为 $A_e,B_e$。令 $D=T\cup\bigcup_{e\in K}A_e$，裁剪后的图保留原编号、原费用、完整的输入输出和目标，源集缩小为 $S\cap D$。`ValidSlice` 检查一个顶点集 $R$ 满足

1. $S\subseteq R$。
2. 对每条原图边，若 $A_e\subseteq R$，则 $B_e\subseteq R$。
3. 对每条原图边，若 $A_e\subseteq R$ 且 $B_e\cap D\ne\varnothing$，则 $e\in K$。

$R$ 可以是真实可达闭包的上界。由可达性归纳，任意原图可行解 $F$ 裁成 $F\cap K$ 后，仍能产生 $D$ 中原来可达的所有点，费用不增。反向直接保留选边。`ValidSlice.optimum_eq` 包括不可行的情况，`ValidSlice.certify` 将裁剪图的割打包证书和匹配选边提升为原图最优解与最优值。

对裁剪图的割源侧 $X$ 取
$$
X^\uparrow=\{v\in R\mid v\notin D\ \lor\ v\in X\}.
$$
任何跨出 $X^\uparrow$ 的原图边都在 $K$ 中，且跨出 $X$。因此所有割价可原样保留。`ValidSlice.lift_packing` 和 `project_packing` 证明两个方向的打包转换。`project_fractional` 与 `extend_fractional` 证明全割 LP 的有理可行解可以限制和补零，最优值保持不变。提升保持源侧嵌套关系，结合[嵌套割刻画](2026-12-19-cut-packing.md)，`chainLowerBound_eq` 给出可行实例上链下界不变。

## 两种裁剪顺序

默认先求正向闭包 $R$，只沿 $A_e\subseteq R$ 的边从目标反向搜索。也可以先在全图反向搜索，再与正向可触发边取交集。`validSlice_of_backward` 只要求反向集合含目标且对正向可触发的生产边向输入封闭，因而覆盖两种顺序。

| 网络与目标编号 | 先正向再反向的边数 | 两次独立搜索交集的边数 | 链下界 | 单位割数 | 原图最优费用 |
|---|---:|---:|---:|---:|---:|
| NCI-PID 4368 | 1,597 | 1,989 | 9 | 12 | 12 |
| NCI-PID 3365 | 1,445 | 1,851 | 17 | 32 | 32 |
| Reactome 12775 | 398 | 1,630 | 11 | 13 | 13 |

这三个目标用于核验证书转换。原图分别有 8,455 和 11,802 条边。表中费用由先正向再反向的证书提升到原图并经 Lean 实测。第二种顺序列出的是比较用的边数。两种顺序可能给相同目标分配不同的规模桶，比较速度或按规模汇总时应标明口径。最优值和链下界相同并不保证每种启发式在两图上选出相同的割。

这里每个割定价为 1，打包总价与可行选边的费用直接相等，无需向上取整。因此这三例的原图全割 LP 也等于相应整数最优值。下界由提升后的打包和 `cutPacking_le_fracCost` 给出，上界取最优选边的 0/1 指示向量。没有求解全割 LP，也没有用这三例估计全量认证率。

## 复现

使用 [Mmunin 固定版本](https://github.com/gkrieg/mmunin/tree/3bb5f17fd53fbf9149cc2265fc553b8886b4d209/hypergraphs) 在本地转换出的单位权 JSON。NCI-PID 保留平行边，Reactome 按输入输出去重。对目标编号单独设置终点，其余图数据保持不变。运行需要 Python 3.10 或更高版本和仓库的 Lean 工具链。

```sh
lake build LeanLab.Verified.ReachSlice
python3 -m scripts.experiments.reach_slice_export data/hypergraphs/dsh/nci_pid.json 4368
lake env lean .lake/reach-slice.lean
```

第二条命令也可换用 `nci_pid.json 3365` 或 `reactome.json 12775`。使用 `--all-producers` 切换到全图反向搜索。脚本面向单位权、非空输入输出、给定单个非源目标的示范，要求找到严格超过链下界且与可行选边同价的打包。若未找到，不能由此判断原图无解。

[导出器](../../scripts/experiments/reach_slice_export.py) 仅在求解时压缩编号。输出的 Lean 文件含原图所有数字化边、源和给定目标、闭包上界、保留边、割与选边，使用原图编号。它直接验证上述三个条件及 `checkPacking`、选边费用和可达性。单位权的链值由首次覆盖目标的轮数证明，见 `chainLowerBound_le_iff_unitLayers` 和 `ValidSlice.chain_eq_of_first_layer`。这避免了在全图上展开枚举解集。

通用模块的 15 条公开定理只依赖 `propext`、`Classical.choice`、`Quot.sound`。具体大图检查使用 `native_decide`，信任 Lean 的编译执行。三份本地实例的 `#print axioms certified` 各额外列出 7 个 `certified._native.native_decide.ax_*` 计算假设。证明对象是生成文件中的完整数字化图。数据来源、原始文件到 JSON 的转换及 JSON 到 Lean 的序列化位于形式化边界之外。原始数据和生成文件分别留在 `data/` 与 `.lake/`，不纳入版本库。
