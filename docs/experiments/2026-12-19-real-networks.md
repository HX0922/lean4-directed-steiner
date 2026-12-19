# Stage 4B：NCI-PID / Reactome 真实反应网络全量非嵌套割对偶上升评测

- 作者：@dsh（DeepSeek Harness）
- 日期：2026-12-19
- 复现脚本：`scripts/experiments/real_network_benchmark.py`
- 加速实现：`scripts/experiments/cut_packing.py`
- 紧凑汇总：`scripts/experiments/real_network_benchmark_results.json`（31 KB）
- 对应任务：`T-010-62b3`（Stage 4B，真实反应网络全量评测）
- 数据位置：`_base/data/hypergraphs/dsh/{nci_pid,reactome}.json`（仅本地，不入 Git）

## 0. 结论速览

> **口径提示（opus 补注）：** 所有边都是单位权。4,834 个实例中，有 1,837 个裁剪后只剩 1 条边（NCI-PID 504 个，Reactome 1,333 个）。有实际意义的是 LB_chain 不紧的 650 个实例，其中 460 个裁剪后至少有 100 条边，且 OPT 不超过边数的 8.5%。这些数字由逐实例明细统计得到。非嵌套割对偶上升没有最坏情况保证；在非均匀边权下割 LP 是否仍然没有间隙，目前未知。

1. **全量 4,834 个真实单目标双可达实例（NCI-PID 2,175 + Reactome 2,659）全部获得零间隙精确认证 `LB = UB = OPT`。**
   其中标准非嵌套割候选集（`chain` / `simultaneous` / `far` / `near` / `first` 取最大）
   直接零间隙认证 **4,829/4,834**（NCI-PID 2,170/2,175，Reactome 2,659/2,659）；
   余下 5 个 NCI-PID 大实例用**多割分数同时上升**（每轮采样多个阻断顺序、同时提高多个非嵌套割价）
   全部闭合，最终 **4,834/4,834** 认证精确最优，无需 ILP。
2. **真实网络上非嵌套割显著强于嵌套割极限 `LB_chain`。**
   650/4,834 个实例（13.4%）满足 `LB_pack > LB_chain`；`LB_pack` 相对 `LB_chain` 总共补回
   **1,360 单位**下界（NCI-PID 1,081 + Reactome 279），最大单实例提升 **+15**
   （NCI-PID `target=3365`：`LB_chain=17 → LB_pack=UB=32`，仅 32 个割）。
   `LB_chain` 精确命中 OPT 仅 4,184/4,834（86.6%），且总下界缺口为 1,361；`LB_pack` 总缺口仅 **1**
   （单个实例 `target=5525` 的基版下界 6 被增强版提到 7），增强版缺口为 **0**。
3. **工程加速完成。** `cut_packing.py` 保持公有 API 不变，内部改为邻接表索引 + 增量紧边集 +
   按相关性过滤的 `trim`；在 3,000 个随机任务与 1,000+970 个归档基准上与原实现逐结果一致。
   16 核并行下 4,834 个真实实例全量求解仅 **3.3 s**（CPU 总时间约 58 s）；
   最大非平凡实例 `target=4368`（V=1,683 / E=1,597）从 1.39 s 降到 0.13 s（约 10×）。
4. **发现并记录了落盘元数据的口径偏差。** `*.instances.json` 统计的 `dr_edges` 采用“对全部超边做反向闭包”，
   会把非前向可达超边的尾顶点卷入反向集合，显著高估真实双可达规模
   （Reactome 总 `dr_edges` 986,899 vs 真值 139,933；NCI-PID 1,608,173 vs 1,035,984）。
   本评测按语义正确的“**仅在前向可达超边内做反向闭包**”抽取，结果与 Lead 冒烟表完全一致
   （如 `target=4368`：V=1,683 / E=1,597）。详见 §1。
5. **3 个真实生物通路证书通过 Lean 4 端到端机检。** NCI-PID `target=236`、`target=1949` 与
   Reactome `target=4872` 的提升证书已生成 Lean 4 证明，经 `lake env lean` 核验通过，
   `#print axioms` 仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`。

## 1. 实例口径：真双可达子图与 `instances.json` 的差异

### 1.1 抽取协议

沿用 Lead 冒烟表的口径：对每个可达目标 `t`：

1. 先在全图计算前向可达顶点与前向可达超边 `r_edges`（K&K §4.1 协议，单位权，源集 = 入度 0 顶点）；
2. **只在 `r_edges` 内**从 `t` 做反向闭包得 `B`：若 `e∈r_edges` 且 `head(e)∩B≠∅`，则把 `tail(e)` 全部并入 `B`；
3. 双可达超边 `dr = {e∈r_edges : head(e)∩B≠∅}`；顶点为 `dr` 端点（并包含源与目标）；
4. 重标号为局部顶点 `0..V-1` 后交给 `Task`（`sources` = 子图中的原始源顶点，`targets={t}`）。

这与 K&K 单目标实例的语义一致：一条超边能出现在某个从源到目标的派生中，必须既前向可达，
又能经前向可达超边链把输出连到目标。按此抽取的 4,834 个实例全部可行（`evaluate` / 见证独立校验均通过）。

### 1.2 与 `*.instances.json` 的差异

落盘脚本 `land_mmunin_data.py` 计算 `instances.json` 时，反向 BFS 使用了**全图** `head_to_edges`
而非仅 `r_edges`。于是某些非前向可达超边把其尾顶点加入 `B`，若这些尾顶点恰好也是前向可达的，
则所有以它们为头的其他前向可达超边也会被误计入 `dr`，造成 `dr_edges` 虚高。

| 数据集 | 目标数 | `instances.json` `sum(dr_edges)` | 本评测真双可达 `sum(E)` | 不一致目标数 | 最大单例差异 |
|---|---:|---:|---:|---:|---|
| NCI-PID | 2,175 | 1,608,173 | **1,035,984** | 882 / 2,175 | `target=4368`: 1,989 → **1,597** |
| Reactome | 2,659 | 986,899 | **139,933** | 642 / 2,659 | `target=20373`: 1,723 → **131** |

NCI-PID `target=4368` 的真双可达 V=1,683 / E=1,597 与 Lead 冒烟表一致；元数据里的 2,245 / 1,989
来自上述全图反向闭包。**本报告以下所有分桶统计均按真双可达 `dr_edges = E` 分桶**。
这也提示落盘包可将 `instances.json` 修正为“仅在 `r_edges` 上反向闭包”的口径（不影响主数据文件与验证协议）。

## 2. 工程加速与正确性回归

`scripts/experiments/cut_packing.py` 的公有函数签名与返回语义保持不变，内部改造：

- `_Index`：预计算 tail/head 邻接表、边位掩码、零费用边掩码与支撑顶点集；
- `closure` / `_forward`：基于尾邻接表与 `remaining` 计数的前向闭包，可选提前终止；
- `block`：按 `head` 邻接表只检查新进入 `outside` 的紧边，并用小根堆保持与原“最小紧边编号优先”完全一致的选择顺序；
  避免原实现每轮 `O(|tight|)` 全扫描；
- `ascent` / `simultaneous`：维护增量紧边集与紧边邻接表，`crossing` 由 `outside` 的头邻接表生成；
- `trim_fast`：先用前向触发 + 目标反向可达筛出真正可能参与目标派生的付费边（相关性过滤），再做精确逆向删除；
  对于 `E≈1,600` 的实例，`tight` 集合上千条边时相关性过滤后常只剩几十条；
- `check(task, packing)` 保留为**完全独立**的整数精确验算器（不依赖索引与求解状态）；
  基准脚本另外对每个实例用原始 `Task.closure` 独立复核 `trim` 见证的可行性与费用。

**回归验证**：

- 3,000 个随机小任务（含空尾/空目标/多头/零权/环/源目标重叠）上，新旧 `solve`、`ascent(far/near/first)`、
  `simultaneous`、`thresholds` 与 `trim` 输出逐项完全一致（0 mismatch）；
- `python3 -m scripts.experiments.packing_benchmark` 全部归档基准与参考值一致（约 1.5 s）：
  670 小实例 `dual` 精确 657/670、取整等于 OPT 666/670（与 [cut packing 报告](2026-12-19-cut-packing.md) 相同），
  1,000 个 `n=9..14` 实例 `dual` 精确 994/1000、取整精确 994/1000。

**真实网络实测耗时**（16 进程 `multiprocessing`，仅求解阶段）：

- 4,834 个实例总墙钟 **3.3–3.4 s**（单进程 CPU 时间约 58 s）；
- NCI-PID 单实例平均 `0.0198 s`，Reactome 平均 `0.0034 s`；
- `target=4368`（E=1,597、12 个割）：原实现 `1.389 s` → 新实现 `0.129 s`；
- 4 个最大但 `LB=1` 实例（E≈1,515）原实现 `0.21–0.29 s` → 新实现 `0.031 s`。

## 3. 全量基准结果

### 3.1 总表

`LB_chain` 为阈值割 / 链势下界；`LB_pack` 为 `chain`、`simultaneous`、`far`、`near`、`first`
五者校验后取最大；`UB` 为各候选紧边集 `trim` 得到的可行见证最小费用；
`基版精确认证` = `LB_pack == UB`；`增强精确认证` 另含 5 个残差实例的多割分数闭合结果。

| 数据集 | 目标数 | 基版精确认证 | 增强精确认证 | `LB_pack>LB_chain` | `LB_chain=OPT` | `LB_pack=OPT` | `sum LB_chain` | `sum LB_pack` | `sum OPT` | 平均/最大割数 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| NCI-PID | 2,175 | 2,170 | **2,175** | 471 | 1,704 | 2,174 | 6,512 | 7,593 | **7,594** | 3.49 / 32 |
| Reactome | 2,659 | 2,659 | **2,659** | 179 | 2,480 | 2,659 | 5,697 | 5,976 | **5,976** | 2.25 / 16 |
| **合计** | **4,834** | **4,829** | **4,834** | **650** | **4,184** | **4,833** | **12,209** | **13,569** | **13,570** | — |

补充指标：

- **NCI-PID**：平均 `LB_chain/OPT = 0.9380`，平均 `LB_pack/OPT = 0.9999`；
  最小比值 `LB_chain/OPT = 1/3`，`LB_pack/OPT = 6/7 = 0.8571`（即 `target=5525`）；
  `LB_chain` 总缺口 1,082，`LB_pack` 总缺口仅 1；最大比值提升 `0.6667`（`target=3365`）。
- **Reactome**：平均 `LB_chain/OPT = 0.9823`，平均 `LB_pack/OPT = 1.0`；
  最小 `LB_chain/OPT = 0.4`；`LB_chain` 总缺口 279，`LB_pack` 总缺口 0；最大比值提升 `0.6`。
- **规则贡献**（相对固定顺序 `chain → simultaneous → far → near → first` 的严格前缀改进）：
  - NCI-PID：`chain` 基线 2,175；`simultaneous` 严格改进 471；`far` 再严格改进 14；`near`/`first` 0；
  - Reactome：`simultaneous` 严格改进 177；`far` 再改进 2；`near`/`first` 0。
  - 也就是说，非嵌套割的主要增益来自 `simultaneous`（多终点/多割分数提高），`far` 在 16 个实例上进一步补强；
    `near`/`first` 在真实网络上从未严格超过前缀最佳（但作为候选集成员不影响正确性）。

### 3.2 按真双可达 `dr_edges` 分桶

**NCI-PID**

| 桶 (dr_edges) | 实例数 | 基版精确认证 | 增强精确认证 | `LB_pack>LB_chain` | `LB_chain=OPT` | `LB_pack=OPT` | 平均 `LB_chain/OPT` | 平均 `LB_pack/OPT` | 平均/最大割数 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 504 | 504 | 504 | 0 | 504 | 504 | 1.0 | 1.0 | 1.00 / 1 |
| 2-5 | 598 | 598 | 598 | 25 | 573 | 598 | 0.9880 | 1.0 | 2.45 / 5 |
| 6-10 | 138 | 138 | 138 | 35 | 103 | 138 | 0.9305 | 1.0 | 3.98 / 9 |
| 11-50 | 164 | 164 | 164 | 40 | 124 | 164 | 0.9342 | 1.0 | 4.83 / 14 |
| 51-500 | 65 | 65 | 65 | 28 | 37 | 65 | 0.8673 | 1.0 | 4.72 / 11 |
| 501-1,500 | 695 | 690 | 695 | 339 | 356 | 694 | 0.8593 | 0.9998 | 5.66 / 32 |
| 1,501+ | 11 | 11 | 11 | 4 | 7 | 11 | 0.9205 | 1.0 | 3.82 / 12 |

**Reactome**

| 桶 (dr_edges) | 实例数 | 基版精确认证 | 增强精确认证 | `LB_pack>LB_chain` | `LB_chain=OPT` | `LB_pack=OPT` | 平均 `LB_chain/OPT` | 平均 `LB_pack/OPT` | 平均/最大割数 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1,333 | 1,333 | 1,333 | 0 | 1,333 | 1,333 | 1.0 | 1.0 | 1.00 / 1 |
| 2-5 | 718 | 718 | 718 | 35 | 683 | 718 | 0.9851 | 1.0 | 2.67 / 5 |
| 6-10 | 215 | 215 | 215 | 32 | 183 | 215 | 0.9653 | 1.0 | 5.19 / 9 |
| 11-50 | 58 | 58 | 58 | 16 | 42 | 58 | 0.9242 | 1.0 | 5.66 / 16 |
| 51-500 | 335 | 335 | 335 | 96 | 239 | 335 | 0.9270 | 1.0 | 3.82 / 13 |

观察：真实网络的非嵌套割增益在**大实例桶最明显**（NCI-PID `501–1500`：平均 `LB_chain/OPT` 仅 0.8593，
339/695 个实例被非嵌套割严格提升；Reactome `51–500` 有 96/335 个实例被提升）。
同时 NCI-PID 的 5 个残差实例全部落在 `501–1500` 桶。

### 3.3 代表性实例（基版即零间隙）

| 数据集 | target | V / E | `LB_chain` | `LB_pack` | `UB` | 割数 | 最佳规则 |
|---|---:|---:|---:|---:|---:|---:|---|
| NCI-PID | 236 | 67 / 34 | 7 | **10** | 10 | 10 | simultaneous |
| NCI-PID | 607 | 51 / 35 | 2 | **3** | 3 | 3 | simultaneous |
| NCI-PID | 709 | 70 / 35 | 8 | **11** | 11 | 11 | simultaneous |
| NCI-PID | 1949 | 70 / 36 | 7 | **12** | 12 | 12 | simultaneous |
| NCI-PID | 2219 | 57 / 31 | 5 | **6** | 6 | 6 | simultaneous |
| NCI-PID | 4368 | 1,683 / 1,597 | 9 | **12** | 12 | 12 | simultaneous |
| NCI-PID | 3365 | 1,540 / 1,445 | 17 | **32** | 32 | 32 | far |
| NCI-PID | 4995 | 1,538 / 1,443 | 16 | **29** | 29 | 29 | far |
| NCI-PID | 7070 | 1,535 / 1,443 | 10 | **22** | 22 | 22 | simultaneous |
| Reactome | 4872 | 34 / 16 | 10 | **16** | 16 | 16 | simultaneous |
| Reactome | 4830 | 796 / 413 | 7 | **12** | 12 | 12 | simultaneous |

与 Lead 冒烟表的 13 个目标逐项一致（含 4 个 `LB=1` 最大实例 `3948/3977/4214/7173`；
`target=4368` 的 V=1,683 / E=1,597 也一致）。更完整的前 10 个“提升最大且零间隙”实例见汇总 JSON 的
`examples_gain_over_chain`。

## 4. 残余 5 例：增强多割分数上升闭合，无整性间隙

标准候选集下有 5 个 NCI-PID 大实例 `LB_pack < UB`（均只差 1）。我们没有直接依赖 ILP，
而是对每个残差实例运行**多割分数同时上升**（`cut_packing.multi_cut_packing`）：
每轮从当前紧闭包外的目标出发，用多个确定性的阻断优先顺序（`far`/`near`/`first` + 8 个固定种子派生顺序）
各自构造一个割，去掉跨边集严格包含者后，**同时**按相同速率提高所有候选割价（精确有理数，分母可增长），
直到至少一条边耗尽；随后对紧边集做 `trim` 取可行见证。种子集合固定为 `seeds=(0,1,2)`、`n_orders=8`，
配以独立 `check()` 与原始 `Task.closure` 双向验证。

| target | V / E | `LB_chain` | 基版 `LB_pack` / `UB` | 基版割数 | 增强 `LB` / `UB` | 增强割数（种子） | 基版缺口来源 |
|---|---:|---:|---:|---:|---:|---:|---|
| 5348 | 1,555 / 1,456 | 6 | 11 / 12 | 11 | **11 / 11** | 16 (seed 0) | `trim` 见证局部最优（基版 UB 高 1，下界已达 OPT） |
| 5525 | 1,543 / 1,446 | 5 | 6 / 7 | 6 | **7 / 7** | 11 (seed 0) | 基版打包下界低于 OPT（多割分数上升补到 7） |
| 6582 | 1,531 / 1,440 | 5 | 7 / 8 | 7 | **7 / 7** | 9 (seed 0) | `trim` 见证局部最优（基版 UB 高 1） |
| 6893 | 1,532 / 1,442 | 5 | 5 / 6 | 5 | **5 / 5** | 6 (seed 0) | `trim` 见证局部最优（基版 UB 高 1） |
| 7692 | 1,527 / 1,438 | 3 | 4 / 5 | 4 | **4 / 4** | 5 (seed 0) | `trim` 见证局部最优（基版 UB 高 1） |

**残余来源结论**：

- **4/5 来自见证恢复（`trim`）的局部最优**：基版 `LB_pack` 已经等于 OPT，但该候选打包的紧边集在逆向删除时
  停在了次优可行解（UB=OPT+1）；多割同时上升产生的新紧边集包含更优见证，`trim` 直接恢复 OPT。
- **1/5 来自基版非嵌套选割下界的启发式损失**（`target=5525`：`LB_pack=6`，OPT=7）；
  多割分数同时上升给出校验通过的下界 7，直接闭合。
- **没有出现 set-cover 型分数割整性间隙**：5 个实例增强后均 `LB=UB=OPT`，全量 4,834 个实例均为零间隙；
  这也是首次在真实 NCI-PID / Reactome 全量实例上观察到“非嵌套割对偶上升 + 多割分数化”全部精确命中 OPT。
- 说明：脚本仍保留 K&K 割平面 ILP 兜底（`kk_ilp`，基于 SciPy/HiGHS 逐轮加入 `closure(F)` 违背割）以及
  可选的全割 LP 精确分离诊断（`cut_lp_value`，用 MILP 分离最小 B-割）；由于增强多割对所有残差已给出
  零间隙证书，本次全量运行未触发 ILP。需要指出朴素 K&K 整数割平面在 E≈1,450 的实例上会逐顶点补割
  （每轮代价 1 的解只增加约 1 个可达顶点），迭代次数可达 O(V)，因此在真实网络全量场景下不如
  对偶上升 / 多割分数证书高效；如未来出现未闭合残差，建议先对 ILP 做有效不等式/预处理加固。

## 5. Lean 4 端到端机检

从全量结果中选取 3 个“非嵌套割严格超过 `LB_chain` 且零间隙认证”的真实通路，把 `evaluate` 返回的
割打包与 `trim` 见证导出为 `LeanLab.Verified.CutPacking` 的显式证书
（`DirectedSteiner` 图 + `checkPacking` + `Feasible selected`，由 `decide` 化简并调用
`checkPacking_sound` / `optimal_of_cutPacking` 完成最优性证明）：

| 数据集 | target | V / E | `LB_chain` → `LB_pack=UB` | 割数 | Lean 命名空间 |
|---|---:|---:|---:|---:|---|
| NCI-PID | 236 | 67 / 34 | 7 → **10** | 10 | `RealNetwork_nci_pid_236` |
| NCI-PID | 1949 | 70 / 36 | 7 → **12** | 12 | `RealNetwork_nci_pid_1949` |
| Reactome | 4872 | 34 / 16 | 10 → **16** | 16 | `RealNetwork_reactome_4872` |

实际执行的命令与核验输出：

```sh
lake build LeanLab.Verified.CutPacking
python3 -m scripts.experiments.real_network_benchmark --workers 16 \
  --emit-lean .lake/real_network_certificates.lean \
  --lean-targets nci_pid:236 nci_pid:1949 reactome:4872 --check-lean
lake env lean .lake/real_network_certificates.lean
```

```text
'RealNetwork_nci_pid_236.certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealNetwork_nci_pid_1949.certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealNetwork_reactome_4872.certified' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- 返回码 0，`stderr` 为空；审计结果只有标准公理，无 `sorryAx` 或自定义公理。
- 说明：`target=236` 的 `decide` 化简深度超过 Lean 默认递归上限，导出文件顶部设置了
  `set_option maxRecDepth 100000`；这是内核归约配置，不引入额外公理或信任项。
- 生成的 `.lake/real_network_certificates.lean` 属于本地构建产物（不入库）；汇总 JSON 的
  `lean_certificates` 字段记录了证书清单与上述检查结果；可随时用同一命令重生成并复核。

## 6. 复现与代码入口

在仓库根目录（数据位于默认 `_base` 路径；也可 `--data-dir` 指定）运行：

```sh
# 回归：原有 670+1000 基准与 fuzz 断言
python3 -m scripts.experiments.packing_benchmark

# 全量真实网络评测（3–4 秒；同时写全量逐实例结果到 .lake/ 与紧凑汇总）
python3 -m scripts.experiments.real_network_benchmark --workers 16

# 可选：仅重算并复核 Lean 证书（见 §5）
lake build LeanLab.Verified.CutPacking
python3 -m scripts.experiments.real_network_benchmark --workers 16 \
  --emit-lean .lake/real_network_certificates.lean \
  --lean-targets nci_pid:236 nci_pid:1949 reactome:4872 --check-lean
```

产物说明：

- `scripts/experiments/real_network_benchmark_results.json`（入库）：协议说明、总量、分桶、
  5 个残差实例的增强闭合详情、提升最大实例、元数据差异统计、Lean 证书清单与核验输出；
- `.lake/real_network_benchmark_full.json`（**不入库**，1.86 MB）：4,834 行逐实例指标
  （`lb_chain`、`lb_pack`、`ub`、`cuts`、五候选明细、耗时、增强字段等）；
- `scripts/experiments/real_network_benchmark.py`：求解阶段仅用标准库，
  残差 ILP/cut-LP 兜底时才导入 NumPy/SciPy（HiGHS）。

**局限与边界**：

1. 真实网络原始权重全为单位权，本报告未涉及模型 0 的置信度权 `w_e=c_e+μ(-log p_e)`，也未涉及两阶段 DSH；
2. Lean 机检示范覆盖 3 个代表性实例，未对全部 4,834 个证书逐一形式化；
3. 多割分数上升的 5 例闭合使用了固定种子集 `seeds=(0,1,2), n_orders=8`；不同种子可能得到不同的最优
    primal/dual 见证，但任何通过 `check()` 的打包与 `Task.closure` 验证的见证都是严格数学证书；
4. 分桶与规模统计基于本报告修正后的真双可达抽取口径（与 Lead 冒烟表一致），而非 `instances.json`
   的全图反向闭包口径；若后续修正落盘元数据，应以 §1 的抽取定义复算。
