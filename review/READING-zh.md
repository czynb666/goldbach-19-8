# 二元 Goldbach 均方估计核读指南

这份指南供独立核读使用。[当前工作稿](../paper/goldbach-19-8.pdf)的第 2、3、4、5、6、7 节分别从第 4、9、14、17、21、26 页开始。第 28 页列出了 Lean 检查范围。

下表和正文中的页码统一对应当前工作稿。[v1.0.0 论文](https://github.com/czynb666/goldbach-19-8/releases/download/v1.0.0/goldbach-19-8.pdf)的分页有所不同。两版均未经过人工数学核读。欢迎记录证明中的缺口、反例和需要补充的细节。

## 待核实的命题

假设全部本原 Dirichlet 特征的 $L$ 函数满足 GRH，包括黎曼 ζ 函数。记 $R(n)=\sum_{j+k=n,\ j,k\ge1}\Lambda(j)\Lambda(k)$。这里计有序对，并包括素数幂。请核查论文是否证明了对任意固定 $\varepsilon>0$ 有

$$
\sum_{X_0<n\le 2X_0}|R(n)-n\mathfrak S(n)|^2\ll_\varepsilon X_0^{19/8+\varepsilon}.
$$

求和取所有整数。只有推论 1.2 限制为不能写成两个素数之和的偶数，其中两个素数允许相等。论文没有给出无条件结论，也没有排除所有例外。

## 与已有结果比较

本文的例外集指数弱于 Droll 和 Alpha Squared Labs 的结果。请对照[原文及源码中的量](PRIOR-WORK.md)，重点核读全体整数的双侧误差平方和。已有的少表示计数只限制表示数偏低的一部分偶数。比较平方估计还须核对被减掉的项和主项是否相同。

## 从结论倒推

先读第 26–27 页。取 $Y=4X_0$、$Q=\lfloor\sqrt{Y}\rfloor$，把 $S^2$ 分成 $D^2$、$2M_0D$ 和 $M_0^2$。核对 $T^2$ 的系数为何是 $n-1$、混合项和奇异级数尾部的平方代价是否能控制在 $Y^{2+o(1)}$。若同意这一步，主要问题就集中到命题 6.2 的 $\int |D|^4\ll_\varepsilon Q^{19/4+\varepsilon}$。

**首次核读建议优先看第 17–25 页。** 可以暂把式 (2.11)、(4.1)、(4.5) 以及原始观测点的间距和分母条件列作输入，从第 5 节开始逐式重建。随后再回到前文核查这些输入。下表列出了每段最值得单独重做的推理。

| 位置 | 核读任务 | 建议先检验的情形 |
|---|---|---|
| [第 2 节](../paper/src/grid.tex)，第 4–9 页 | 从 GRH 导出引理 2.1，追踪非单位剩余类、主特征极点和导数项。单独推导式 (2.11) 中的 $J$ 因子。 | $h=1$、诱导特征、$\Delta=1/Y$ 和分母接近上限时的统一性 |
| [第 3 节](../paper/src/grouping.tex)，第 9–14 页 | 从固定的原始观测点出发，重建秩一和秩二的格点估计，核对 (3.7)。检查禁止区间的左端点能否一并排除。 | 在 $p+c_0=1/2$ 时，四个等长组能否躲过反证 |
| [第 4 节](../paper/src/samples.tex)，第 14–17 页 | 从有序素因子前缀恢复唯一三元组。逐个分离截断，检查同一个多项式 $C$ 能否用于全部观测。重算删点代价。 | 重素因子、$p\mid q$、同一分子对应多个位移、$X<Y$ 时 $B=Y/M$ |
| [第 5 节](../paper/src/graph.tex)，第 17–21 页 | 从 (4.5) 重新计数有序矩形，核实先交换两对标签再固定一对时，(5.6) 的顶点上界和最小出度是否能同时成立。 | 两个小区间相同、环、标签重复、合数分母含固定素数 |
| [第 6 节前半](../paper/src/paths.tex)，第 21–24 页 | 从两步路径构造同一平面，推导 (6.5) 的分母界。逐个验证两端约分和中间点整数等式，核对删去的路径数。 | 投影退化、非单位分子、舍入整数为负、分母与位移不等大 |
| [第 6 节后半](../paper/src/paths.tex)，第 24–25 页 | 从 (6.9) 与引理 6.1 还原指数矛盾。区分指定到一行的路径与该行中全部可用的路径。 | 各点度数不同、旋转后的标签乘积含平方、端点重合 |
| [第 7 节](../paper/src/transfer.tex)与[推论](../paper/src/exceptional.tex)，第 26–27 页 | 逐项比较实变区间与整数区间、正负相位、绝对收敛和充分大例外整数的下界。 | 奇数、素数平方和两个相等素数 |

## Lean 复核范围

[逐项核对 Lean 定理原文](../verification/lean/scope.log)时，请先看不等号左端。第一个出现 $19/8$ 的地方是原始定理的假设。后面无须 GRH 的 [coefficient_error](../lean/Goldbach19/FareyTransfer.lean#L21) 控制的是 $\widehat G(n)-n\mathfrak S(n)$ 的平方和。论文主定理要控制的则是 $R(n)-n\mathfrak S(n)$ 的平方和。

[反向推导](../lean/Goldbach19/FourierScope.lean)说明自由选择见证时取 $D=0$、$M=S$、$G=S^2$，前三项为零，第四项就是所求均方。允许改变常数时，两套前提等价。对论文的非增权，Lean 还证明了[模型延拓误差](../verification/lean/scope.log#L171-L185)满足 $\int |M_0^2-G|^2\ll_\eta X^{2+\eta}$。核查时请留意非增性单列为一个前提。仅靠截止函数两端的取值，无法使用这里的分部求和。

现在有两条推论可供核对，两条都需要额外解析输入。

1. [第一条](../verification/lean/scope.log#L186-L209)仍需 $\int|D|^4$ 与 $\int|M_0D|^2$ 的界。二者使用同一权、同一分区及同一尺度。
2. [第二条](../verification/lean/scope.log#L351-L362)采用本原 Dirichlet GRH，包含导子 1。对论文的光滑非增权，令 $H=X^{65/96}$。在选中分数满足 $q\le X^{1/3}$ 且 $q|\beta|\le X^{-2/3}$ 时，Lean 已证明 $|D|\ll H$。[换权证明](../lean/Goldbach19/DampedShort.lean)从指数权出发，用几何级数恢复部分和，再做分部求和。请检查去掉零频、跨越圆周接缝和 $4X$ 处的截止值。

第二条仍缺 [HighFourth](../verification/lean/scope.log#L241-L254)。在没有任何这种既约分数且 $|S|>H$ 的点集上，需要证明 $|S|^4$ 的积分为 $O_\varepsilon(X^{19/8+\varepsilon})$。请核对正文构造图时是否始终使用同一批大值点，以及它们是否足以控制这个具体集合。

[有限网格路线](../verification/lean/scope.log#L385-L447)给出了证明 HighFourth 的一个充分条件。令 $\delta=\varepsilon/2$，取任意平移 $t$，在 $x_j=t+j/(4X)$ 上选出同一批指标 $J$。要求 $V\le|S(x_j)|<2V$ 且 $|S(x_j)|>X^{11/16+\delta/2}$，选中的分母在 $[P,2P)$ 中，所有分母不超过 $4X$ 的既约主项在这些点上都至多为 $|S|/2$。还需证明

$$
\#J\, V^4\ll_{\psi,\delta}(4X)X^{19/8+\delta}.
$$

核查时请区分选中分母的上限 $Q$ 和同时比较所有主项时的上限 $4X$。这里对所有平移要求统一的计数上界。Lean 已证明[间距和误差比较](../lean/Goldbach19/GridGeometry.lean)以及[从计数到积分的推导](../lean/Goldbach19/GridCount.lean)。[有限例子](../verification/stress/blocks.py)使用人为设定的高度检验分组和平均。另有一个[真实素数和的边界例子](../verification/stress/README.md#why-model-dominance-has-no-cutoff-at-4096)。在 $X=4097$、$\theta=1/30$ 时，该点属于 HighFourth 所用的集合，但所选主项超过 $|S|/2$。短弧唯一性的起点不能直接移用到全主项比较。

[折叠计数](../verification/lean/scope.log#L552-L565)现已由本原 Dirichlet GRH 和截断条件推出。记 $Y=4X$，每个区块在所有 $1\le q\le Y$、$T\ge0$ 下都有

$$
V^2 \#\{j\in J:\|qx_j\|\le T\}\ll_\psi Y(q+YT)\log^4(3Y).
$$

请核对分母 1、非互素分子、圆周接缝及等距并列。Lean 用指数权和分部求和避开了引理 2.1 的导数界，比正文多两个对数因子。对原始选中分母取 $T=Y^{-1/2}$，再按 $q$ 求和。由此在固定 $\delta>0$ 时可排除小分母和小区块。

[临界区块的充分条件](../verification/lean/scope.log#L589-L634)仍须证明临界区块的统一计数界。此时 $P$ 和 $|J|$ 都严格大于 $X^{3/8+\delta/2}$，$PV^2>X^{15/8+3\delta/4}$，$V^2\le X^{3/2+\delta/4}$。所有折叠界还必须同时成立，允许把常数和对数换成 $X^{\delta/4}$。请从这一批实际点出发，检查第 3–6 节能否补上这一步。第 6 节末的指数运算在闭边界上允许等号，不能直接去掉 $\varepsilon$。

[乘积版本](../verification/lean/scope.log#L703-L760)已把上述条件等价地限制到有长乘积的区块。这里 $X$ 是整数区间尺度，$Y=4X$，用 $L$ 表示论文第 3 节中的乘积长度。用同一组点和相位展开后，Lean 证明若超出目标，就能选到 $L>X^{7/8+\delta/4}$ 且 $LV^2>X^{19/8+\delta/2}$ 的乘积。尚须排除这些乘积造成的超额贡献。[双侧偏差推论](../lean/Goldbach19.lean#L218)保留了完全相同的计数前提。

[另一方向的倍数计数](../lean/STATUS.md#counting-multipliers)固定原观测点，改变乘数。可先核对同一行列式的两个乘数之差，再由折叠集合包含原观测点验证高度下界。这[九项声明](../verification/lean/multipliers.log)均已纳入重放。

[单个因子的长度限制](../lean/Goldbach19/FlatLength.lean#L109)适用于每个权为 $1$ 或 $\log$ 的因子。若其区间左端点为 $W$，则任取 $\eta>0$，在充分大的尺度上统一有 $WV\le L X^\eta$。取 $\eta=\delta/16$ 可得 $W\le X^{5/16-\delta/4}$，从而排除 $j=1,2$。[第一步计数](../verification/lean/scope.log#L863-L898)只涉及 $3\le j\le40$。它与乘积版本等价。

再用[带单调截断的双线性估计](../research/guides/08.md)，可处理至少一个常数权或对数权因子宽度达到 $X^{1/4}$ 的区块。现在必须核对的是 $4\le j\le40$ 的窄因子情形。[最后两条定理的前提](../verification/lean/narrow.log#L47-L73)仍包含这一计数假设。[移去计数假设的试验](../verification/lean/missing-count.log)精确显示了缺口。

可先看[具体截断函数核查](../verification/lean/concrete.log)。此处取 $\psi(x)=\operatorname{smoothTransition}(2-2x)$，把主项和素数和写成有限多项式，并把例外集直接写成不存在两个素数表示的偶数集。第 54 行证明该固定权下两种计数前提等价。第 55–66 行展示实际推论。临时删去计数前提后，[Lean 恰好留下一个计数目标](../verification/lean/without-count.log)。这一步可以用来区分条件推论和主定理的完整证明。

Lean 已证明整数尺度到实尺度的覆盖。直接取整可能遗漏 $2\lfloor x\rfloor+1$。详见[形式化说明](../lean/STATUS.md)。[依赖清单](../verification/lean/dependencies.log#L999-L1179)显示，图计数与实际素数和之间的环节仍缺证明。另可检查 [频率 5 的例子](../lean/checks/CheckAtFive.lean)。取 $X=3$、$Q=3$，则 $\widehat G(5)=-1$ 而 $R(5)\ge0$。这能帮助核对两个误差界的左端。

复核 v1.0.0 时，可以直接看 [Lean 输出](../verification/lean/integration.log) 中的 `CombinedAudit.paper_transfer`。其中 `hMS` 明确要求上述整数尺度均方估计。证明该估计的解析步骤、从素数和构造图、保证路径数以及保证所有假设能同时成立，仍需阅读正文。三个标准逻辑公理的报告不能消除定理的数学前提。

## 记录核读结果

请区分已逐行重算、暂时接受前提、缺少论证、找到反例和未读部分。建议每条意见写明版本、页码与公式号，列出当时可用的假设，指出第一处无法推出的结论。若有反例，请注明它满足哪些原始条件。仅在放宽后的模型上失效，也值得记录其适用范围。
