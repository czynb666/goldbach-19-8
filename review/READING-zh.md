# 二元 Goldbach 均方估计核读指南

[当前论文](../paper/goldbach-19-8.pdf)的两个结论已有[从本原 Dirichlet GRH 出发的 Lean 证明](../lean/Goldbach19.lean#L341)。**GRH 是假设，均方估计和例外集上界是结论。** 主定理不要求另给截断函数、四次矩界或有限计数估计。独立核读仍有两项任务：核对形式命题是否准确表达论文结论，并逐步检查正文的数学论证。两份证明并非逐行对应。

## 先核对命题

假设每个正模数的本原 Dirichlet 特征 $\chi$ 都满足：若 $L(s,\chi)=0$ 且 $0<\Re s<1$，则 $\Re s=1/2$。这包括导子 1，即黎曼 $\zeta$ 函数的情形。记 $R(n)=\sum_{j+k=n,\ j,k\ge1}\Lambda(j)\Lambda(k)$，计有序对，包括素数幂。对每个固定的 $\varepsilon>0$ 和每个实数 $X_0\ge2$，有

$$
\sum_{X_0<n\le 2X_0}|R(n)-n\mathfrak S(n)|^2\ll_\varepsilon X_0^{19/8+\varepsilon}.
$$

求和取区间内**所有整数**，误差的两个方向都计入。第二个结论是：对 $X\ge1$，在 $[4,X]$ 中不能写成两个素数之和的偶数至多有 $O_\varepsilon(X^{3/8+\varepsilon})$ 个。两个素数允许相等。两个估计的常数可以不同。这既不是无条件估计，也不排除所有例外。

本文的例外集指数弱于 Droll 和 Alpha Squared Labs 的结果。请对照[原文及源码中的量](PRIOR-WORK.md)：少表示计数只限制表示数偏低的一部分偶数；比较均方估计时还须核对被减项和主项。

## 从正文结论倒推

先读[卷积推导](../paper/src/transfer.tex)。取 $Y=4X_0$、$Q=\lfloor\sqrt Y\rfloor$，把 $S^2$ 分成 $D^2$、$2M_0D$ 和 $M_0^2$。核对 $T^2$ 的系数为何是 $n-1$，混合项、模型延拓和奇异级数尾部的平方代价是否都能控制在 $Y^{2+o(1)}$。这样就能看出为何关键是 $\int |D|^4\ll_\varepsilon Q^{19/4+\varepsilon}$。

**首次核读建议从图和两步路径开始。** 暂取折叠计数、素数区间、抽样界及原始观测点的间距和分母条件为输入，重建这两段论证，再回查输入。下表用论文源文件和公式标签定位。

| 位置 | 核读任务 | 建议先检验的情形 |
|---|---|---|
| [加性网格](../paper/src/grid.tex) | 从 GRH 推出 `a-grid`，追踪非单位剩余类、主特征极点和导数项。单独推导 `a-fold` 的 $J$ 因子。 | $h=1$、诱导特征、$\Delta=1/Y$、分母接近上限 |
| [因子分组](../paper/src/grouping.tex) | 固定原始观测点，重建秩一和秩二的格点估计，核对 `b-bilinear` 与禁止区间的左端点。 | $p+c_0=1/2$ 时四个等长组能否避开反证 |
| [素数抽样](../paper/src/samples.tex) | 从有序素因子前缀恢复唯一三元组。逐个分离截断，检查同一个多项式 $C$ 能否用于全部观测。重算 `c-range` 到 `c-samples` 的删点代价。 | 重素因子、$p\mid q$、同一分子有多个位移、$X<Y$ 时 $B=Y/M$ |
| [观测对构图](../paper/src/graph.tex) | 从 `c-samples` 重新计数有序矩形。先交换两对标签再固定一对，核对 `d-graph` 的顶点上界和最小出度能否同时成立。 | 两个小区间相同、环、标签重复、合数分母含固定素数 |
| [路径与平面](../paper/src/paths.tex) | 为同一对端点的两步路径构造公共平面，推导 `e-plane` 的分母界。核对两端约分、中间点整数等式与删去的路径数。 | 投影退化、非单位分子、舍入整数为负、分母与位移不等大 |
| [逐行计数](../paper/src/paths.tex) | 从 `e-edge` 和 `e-rows` 还原指数矛盾。区分指定到一行的路径与该行中全部可用的路径。 | 各点度数不同、旋转后标签乘积含平方、端点重合 |
| [卷积](../paper/src/transfer.tex)与[例外集](../paper/src/exceptional.tex) | 比较实数与整数尺度、正负相位、绝对收敛和充分大例外整数的误差下界。 | 奇数、素数平方和两个相等素数 |

## 核对 Lean 证明

先读 [ExplicitEndpoint.paper_bounds](../lean/checks/ExplicitEndpoint.lean#L219)。它写出临界带内的零点条件、正模数上的 Ramanujan 级数和通常的两素数表示。用 `positive_moduli` 和 `classical_series` 核对相位、模数起点和素数 2 的局部因子。主定理的例外集上限是正整数；[failures_eq](../lean/checks/ExplicitEndpoint.lean#L135) 把实数上限的例外集化为取整后的整数版本，[endpoint_iff](../lean/checks/ExplicitEndpoint.lean#L184) 证明两种表述等价。均方区间的右端是 $\lfloor 2X_0\rfloor$；[直接把尺度取整](../lean/Goldbach19/RealScales.lean)可能漏掉 $2\lfloor X_0\rfloor+1$。

[主定理](../lean/Goldbach19.lean#L341)先用 `fixed_cutoff` 取 $\psi(x)=\operatorname{smoothTransition}(2-2x)$，再将 [Boxes.five_count](../lean/Goldbach19/FiveTheorem.lean#L49) 的证明传给 `paper_bounds_of_grh_and_five`。后者单独使用时确实要求 `FiveCount`，可用 [ExplicitEndpoint.five_control](../lean/checks/ExplicitEndpoint.lean#L238) 对照。另有 [deviations_of_grh](../lean/Goldbach19.lean#L352) 给出不限制奇偶的双侧偏差计数。

### 从素数和到有限计数

以下用 $X$ 表示整数尺度，$Y=4X$，$\delta=\varepsilon/2$。

**区分两个系数。** [模型误差](../lean/Goldbach19/FareyTransfer.lean)控制 $\widehat G(n)-n\mathfrak S(n)$，并非 $R(n)-n\mathfrak S(n)$。[频率 5 的例子](../lean/checks/CheckAtFive.lean)取 $X=Q=3$，此时 $\widehat G(5)=-1$ 而 $R(5)\ge0$。再看[自由选择见证的反向推导](../lean/Goldbach19/FourierScope.lean)，以及[模型延拓](../lean/Goldbach19/ModelExtension.lean)如何用非增性做分部求和。四次矩与混合项必须使用同一权、分区和尺度。

**检查换权和大值集合。** 令 $H=X^{65/96}$。当选中分数满足 $q\le X^{1/3}$ 且 $q|\beta|\le X^{-2/3}$ 时，[短弧估计](../lean/Goldbach19/DampedShort.lean)给出 $|D|\ll H$。核查从指数权恢复部分和时的零频、圆周接缝和 $4X$ 处的截止值。[HighFourth](../lean/Goldbach19/HighMinor.lean) 则对没有任何这样的既约分数且 $|S|>H$ 的点积分。

**检查平移网格。** 读 [GridCount](../lean/Goldbach19/GridCount.lean) 时，核查 `high_of_grid` 如何由计数控制积分。对每个平移 $t$，取 $x_j=t+j/(4X)$，在同一批指标 $J$ 上要求 $V\le |S(x_j)|<2V$、$|S(x_j)|>X^{11/16+\delta/2}$，选中分母落在 $[P,2P)$。选中分母至多为 $Q=\lfloor\sqrt Y\rfloor$，但[主项比较](../lean/Goldbach19/AllModels.lean)要求所有分母不超过 $4X$ 的既约主项都至多为 $|S|/2$。核对[间距](../lean/Goldbach19/GridGeometry.lean)和下式对平移的一致性：

$$
\#J\,V^4\ll_{\psi,\delta}(4X)X^{19/8+\delta}.
$$

[有限测试](../verification/stress/blocks.py)用人为设定的高度检查分组与平均。[真实素数和的边界例子](../verification/stress/README.md#why-model-dominance-has-no-cutoff-at-4096)取 $X=4097$、$\theta=1/30$，该点属于 `HighFourth` 的积分集合，但选中主项超过 $|S|/2$。全主项比较只要求对充分大的尺度成立，不能套用短弧唯一性的起点。

### 追踪同一批观测点

[折叠计数](../lean/Goldbach19/FoldedGrid.lean)对每个 $1\le q\le Y$、$T\ge0$ 给出

$$
V^2\#\{j\in J:\|qx_j\|\le T\}\ll_\psi Y(q+YT)\log^4(3Y).
$$

请检查分母 1、非互素分子、圆周接缝和等距并列。Lean 用指数权和分部求和避开正文的导数界，多付两个对数因子。对原始选中分母取 $T=Y^{-1/2}$ 再按 $q$ 求和，核对[临界区块](../lean/Goldbach19/CriticalCount.lean)的条件：$P$ 和 $\#J$ 均严格大于 $X^{3/8+\delta/2}$，$PV^2>X^{15/8+3\delta/4}$，$V^2\le X^{3/2+\delta/4}$。各折叠界须同时成立，常数和对数可吸收到 $X^{\delta/4}$ 中。对照[倍数计数](../lean/Goldbach19/Multipliers.lean)时则固定原观测点，改变乘数。

若超出目标，[长乘积选择](../lean/Goldbach19/ProductCount.lean)保留原平移、观测点、相位与高度，并给出 $L>X^{7/8+\delta/4}$、$LV^2>X^{19/8+\delta/2}$。沿[单因子长度界](../lean/Goldbach19/FlatLength.lean)、[双线性估计](../research/guides/08.md)和[窄因子计数](../lean/Goldbach19/NarrowCount.lean)检查宽度恰为 $X^{1/4}$ 的情形。[五因子约化](../lean/Goldbach19/FiveCount.lean)中的“五”指[恰有五个大因子](../lean/Goldbach19/FiveBlock.lean)，其余因子仍计入剩余乘积。

### 五因子计数为何成立

从 [five_bound 和 no_dense_table](../lean/Goldbach19/FiveTheorem.lean) 倒读反证，逐项核对以下三个环节：

1. [excess_table](../lean/Goldbach19/ExcessTable.lean) 从超额区块推出素数抽样表的能量下界。检查是否沿用原平移和全部观测点。
2. [筛选记录](../lean/Goldbach19/TrimJoinRetained.lean)后，[retained_row](../lean/Goldbach19/ActualRetained.lean) 在所选图上得到行估计。核查[实际样本的投影、边位移和高度](../lean/Goldbach19/ActualSystem.lean)是否同时满足要求，尤其要用选图后调整的密度参数。可对照[整行与选中路径的有限例子](../verification/stress/README.md#why-the-full-row-matters)。
3. 对同一组参数，行估计要求一个量至少为 $1/8$，[row_small](../lean/Goldbach19/RowContradiction.lean) 却证明它严格小于 $1/8$。核对立方位移阈值和严格余量的来源。闭边界允许等号，不能由此去掉 $\varepsilon$。

## 复核记录与旧版

[命题检查](../lean/checks/ChainAuditStatement.lean)用 `STATEMENT_MODE=grh` 比较整个命题，区分只需 GRH 的版本和另需截断或计数的版本。[依赖检查](../lean/checks/ChainAudit.lean)用 `CHAIN_AUDIT_ROOT=CombinedAudit.paper_bounds_of_grh` 追踪实际证明。公理只有 `propext`、`Classical.choice`、`Quot.sound`。GRH 是定理的前提，不会出现在这张公理表中。

见[重放说明](../verification/REPLAY.md)和[本次结果](../verification/lean/grh.log)。依赖链中的 2,305 个项目声明均按名称和种类匹配，其中 1,871 个定理列为导出目标。同一份导出通过四次检查；两次负对照都拒绝了故意改坏的主定理证明。重放检查证明项，不能代替对论文表述和推理的人工核读。

[v1.0.0 的核查资料](../verification/v1/README.md)对应旧版。旧版 `CombinedAudit.paper_transfer` 把整数尺度均方界 `hMS` 作为输入，只由它推出例外集上界。当前版保留了这条引理；判断完整证明的范围，请看 `CombinedAudit.paper_bounds_of_grh` 的两个结论和全部前提。

## 记录核读结果

请区分已逐行重算、暂时接受前提、缺少论证、找到反例和未读部分。建议每条意见注明版本、源文件及公式标签或 Lean 声明名，列出当时可用的假设，指出第一处无法推出的结论。若有反例，请注明它满足哪些原始条件；仅在放宽后的模型上失效，也值得记录其适用范围。
