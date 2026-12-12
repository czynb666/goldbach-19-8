<a id="what-remains-to-prove-in-lean"></a>

# The Lean proof under Dirichlet GRH

**[CombinedAudit.paper_bounds_of_grh](Goldbach19.lean#L341) proves both estimates from primitive Dirichlet GRH for every $\varepsilon>0$.** For $R(n)=\sum_{1\le k<n}\Lambda(k)\Lambda(n-k)$ and the singular series $\mathfrak S(n)$, the conclusions are

$$
\sum_{x<n\le 2x}|R(n)-n\mathfrak S(n)|^2\ll_\varepsilon x^{19/8+\varepsilon}
\quad(x\in\mathbb R,\ x\ge2),\qquad
\#\operatorname{exceptionSet}(X)\ll_\varepsilon X^{3/8+\varepsilon}
\quad(X\in\mathbb N,\ X\ge1).
$$

The first sum includes both parities. The second counts even integers from $4$ through $X$ that are not sums of two primes. [CombinedAudit.deviations_of_grh](Goldbach19.lean#L352) also bounds the number of absolute errors exceeding any $H>0$ in the same real interval by $C_\varepsilon x^{19/8+\varepsilon}/H^2$. These are conditional theorems, not proofs of GRH or of the binary Goldbach conjecture.

The earlier [narrow-product theorem](Goldbach19.lean#L270) took `NarrowCount` as an argument. The new proof constructs the [cutoff](#a-fixed-smooth-cutoff) and proves [the five-factor count](#the-five-factor-count). With $\delta=\varepsilon/2$, this gives `NarrowCount`, `FlatCount`, `ProductCount` and `CriticalCount` in succession. GRH supplies the folded estimate for the passage to `GridCount` and the short-arc estimate used alongside `HighFourth`. No count, cutoff or moment bound appears as an extra hypothesis of the final theorem. See [the statement and replay checks](#statement-and-replay-checks).

## The original implication and the unrestricted Fourier transfer

1. [The original theorem](Goldbach19/GoldbachTransfer.lean#L191) takes the dyadic mean square as an explicit argument `hMS`. The [integration check](Goldbach19.lean) verifies the positive phase and the convolution over positive indices, then assumes that same mean square in `CombinedAudit.paper_transfer`. The conclusion is the prime-pair exceptional count with exponent $3/8+\varepsilon$.
2. [The Fourier transfer](Goldbach19/FourierTransfer.lean#L46) proves a finite inequality at integer scale $X$. The coefficients must agree with the von Mangoldt function through $2X$. Given an integrable comparison $G$ and a splitting of their exponential sum as $D+M$, with the indicated square-integrability, the squared error is at most

$$
5\left(\int |D|^4+2\int |MD|^2+\int |M^2-G|^2+
\sum_{X<n\le 2X}|\widehat G(n)-n\mathfrak S(n)|^2\right).
$$

The proof uses the exact convolution coefficient and Bessel's inequality on the unit circle. [HasFourierBounds](Goldbach19/FourierTransfer.lean#L108) asks for witnesses and a common upper bound $B$ for the four quantities inside the parentheses, counting the mixed integral once. Lean then gives a mean-square bound $25B$. [The final implication](Goldbach19/FourierTransfer.lean#L133) assumes these bounds at $B=AX^{19/8+\varepsilon}$ for all sufficiently large integer $X$ and derives the same exceptional count. The release v1.0.0 predates this second implication.

These are reusable implications. The GRH proof below supplies the estimates for a particular model, using the finite Fourier inequality.

### A converse for unrestricted models

[Lean also proves the converse up to constants](Goldbach19/FourierScope.lean). Write $E_X$ for the dyadic squared error. Take the Mangoldt coefficients through $2X$ and zero beyond. Put the entire resulting polynomial $S$ into $M$, and choose $D=0$, $G=S^2$. The three integrals then vanish and the final sum is exactly $E_X$. Thus

$$
E_X \le B \quad\Longrightarrow\quad
\texttt{HasFourierBounds}\ X\ B
\quad\Longrightarrow\quad E_X \le 25 B .
$$

With a free multiplicative constant and the same threshold quantifiers, the two assumptions are **equivalent**. See `eventual_fourier_bounds_iff`. This is why the estimates must be proved for a specified model.

### Links checked since v1.0.0

* [HeathBrown](Goldbach19/HeathBrown.lean) proves the exact truncated convolution identity for $n\le Y$ and $Y\ge16$, with $Q=\lfloor\sqrt Y\rfloor$, cutoff $Q^{1/16}$ and order 40.
* [RowFamily](Goldbach19/RowFamily.lean) applies the finite row theorem for each denominator and proves $D(\sum P_q)^2\le NL^2(\sum E_q)^2$. The cap $L$ is required on **all** separated paths of the enlarged row. This earlier approach to `Params.no_excess` uses five power estimates and a limit as $Q$ tends to infinity. The final proof instead compares two bounds on the same finite graph.
* [ExtendedModel](Goldbach19/ExtendedModel.lean) defines the sum of translated squares $G$ from §7. For absolutely summable weights zero at 0 and equal to 1 on $[1,2X]$, it proves integrability and $\widehat G(n)=(n-1)\mathfrak S_P(n)$ for $1\le n\le 2X$.

## Transfer for the specified global model

For this model the **coefficient error** in the fourth term above has a Lean proof. For all positive $n,P$, [rankin_tail](Goldbach19/RankinTail.lean#L170) gives a single constant $C$ such that

$$
|\mathfrak S_P(n)|\le Cn^{1/16},\qquad
|\mathfrak S(n)-\mathfrak S_P(n)|\le Cn^{1/16}/P^{3/4}.
$$

[ModelError](Goldbach19/ModelError.lean) combines these estimates on $X<n\le 2X$ when $X\le P^2$. The error per coefficient is at most $6CX^{11/16}$. Summing the squares over $X$ integers gives exponent $1+2(11/16)=19/8$. The paper proves a sharper bound for this term. [The Lean result](Goldbach19/FareyTransfer.lean#L21) requires no GRH. Its left side involves the Fourier coefficients of $G$, **not** the Mangoldt convolution $R(n)$.

In [FareyTransfer](Goldbach19/FareyTransfer.lean), $P=\lfloor\sqrt{4X}\rfloor$ and the weights of $T$ and $S$ are formed with the same cutoff, which equals one on $[0,1/2]$ and vanishes on $[1,\infty)$. Given a cell map taking $t$ to a pair $(q,a)$, Lean uses the local term $\mu(q)T(t-a/q)/\varphi(q)$ and the discrepancy $S-M$. No geometry of the map is needed for the transfer. The later file ArcChoice specifies one measurable map.

The [general hypothesis](Goldbach19/FareyTransfer.lean#L93) requires square integrability of the three functions $D^2,MD,M^2-G$ and upper bounds $B$ for their squared norms. It implies

$$
\sum_{X<n\le2X}|R(n)-n\mathfrak S(n)|^2
\le 5(4B+KX^{19/8}).
$$

For $B=AX^{19/8+\varepsilon}$ the [three-moment transfer](Goldbach19/FareyTransfer.lean#L134) gives the mean square and hence the exceptional count. For a fixed selector, monotonicity supplies one of these estimates as described below.

## Fixed cells and real scales

The [two-moment theorem](Goldbach19.lean#L135) gives the mean square on all real scales and the exceptional count from [two bounds](Goldbach19/TwoBounds.lean#L13) for the chosen cells.

1. [ArcChoice](Goldbach19/ArcChoice.lean) chooses a reduced fraction $a/q$ with $1\le q\le Q=\lfloor\sqrt{4X}\rfloor$ minimizing $q|\beta|$, where $\beta$ is the signed circular displacement. A tie is resolved by minimizing $\beta$, then by a fixed enumeration. The map is measurable. The chosen label satisfies $q|\beta|\le 1/(Q+1)$ and every other label satisfies $q|\beta|\ge 1/(2Q)$. The proof uses these geometric inequalities directly and does not require pointwise agreement with the paper's mediant convention.
2. [FiniteCells](Goldbach19/FiniteCells.lean) proves square integrability of $D^2,MD,M^2-G$ for every finite measurable partition. The original [three estimates](Goldbach19/ArcChoice.lean#L133) ask for numerical bounds at the same scales. The structure named Cutoff fixes just two constant ranges of the weight. The new theorem adds monotonicity on the nonnegative half-line, as in the paper.
3. [RealScales](Goldbach19/RealScales.lean) gives the same exponent for every real $x\ge2$ using two consecutive integer blocks and a larger constant for small scales. The integer block with $m=\lfloor x\rfloor$ alone can omit $2m+1$. This argument applies after returning to the fixed sequence of actual convolution errors.
4. The [example at frequency five](checks/CheckAtFive.lean) distinguishes the coefficient of $G$ from the actual convolution. The [finite graph argument](#the-five-factor-count) controls samples of the prime sum itself.

## The extension estimate is proved

Fix $X\ge1$, $Q=\lfloor\sqrt{4X}\rfloor$ and an observation $t$. Write $d_i=|\beta_i|$ for the distance to $i=(q,a)$. For each omitted label put $r_i=1/(4Qq)$. The lower bound $qd_i\ge1/(2Q)$ puts $[d_i,d_i+r_i]$ in $[1/(2Q^2),1]$. On each side of $t$ these intervals are disjoint by [rational separation](Goldbach19/ArcPacking.lean). Summing

$$
(r_i/d_i)^2\le 2\big(\log(d_i+r_i)-\log d_i\big)
$$

on the two sides gives $\sum_{i\ne i(t)}(qd_i)^{-2}\le64Q^2\log(2Q^2)$. The [kernel bound](Goldbach19/WeightDecay.lean) $2|\beta||T(\beta)|\le1$ follows by summing first differences of the actual nonincreasing weight. After cancelling the selected term in $G$, [ModelExtension](Goldbach19/ModelExtension.lean) uses the upstream totient ratio bound to conclude, for every $\eta>0$,

$$
|M^2-G|\ll_\eta Q^{2+\eta},\qquad
\int |M^2-G|^2\ll_\eta X^{2+\eta}.
$$

This estimate uses neither GRH nor a prime-sum hypothesis. Thus [TwoBounds](Goldbach19/TwoBounds.lean) only needs bounds of order $X^{19/8+\varepsilon}$ for $\int|D|^4$ and $\int|MD|^2$.

## The short arcs and the remaining fourth moment

Write $H=X^{65/96}$. Two local conditions enter [an intermediate theorem](Goldbach19.lean#L148). A label is short at $t$ if $q\le X^{1/3}$ and $q|\beta|\le X^{-2/3}$. For $X>4096$ any short label is necessarily the selected one.

* **ShortError is proved under GRH** for the cutoff used here. It gives $|D(t)|\ll H$ when the selected label is short. The proof needs only Lipschitz continuity on $[0,1]$ in addition to the two constant ranges.
* **[HighFourth](Goldbach19/HighMinor.lean#L64) follows from [the grid count](Goldbach19/GridCount.lean#L170).** For each $\varepsilon>0$ it gives $\int_E |S|^4\ll_\varepsilon X^{19/8+\varepsilon}$ for all sufficiently large integer $X$. Here $E$ consists of points where $|S|>H$ and no reduced label of order at most $Q$ is short. The set depends only on the prime sum and explicit rational distances.

### How Lean changes the weight

[DirichletGRH](Goldbach19/DampedArc.lean#L17) asserts that every zero in the open critical strip of the $L$-function of a primitive Dirichlet character, including conductor one, has real part $1/2$. Fix a short label $i=(q,a)$, write $b=\beta$ and $e(u)=\exp(2\pi i u)$. The [sequence](Goldbach19/DampedShort.lean#L14) has $a_0=0$ and

$$
a_n=\Lambda(n)e(n(b+a/q))-\frac{\mu(q)}{\varphi(q)}e(nb),\qquad n\ge1.
$$

Let $r=\exp(-1/X)$, $U(s)=\sum_{n\ge1}r^n a_n e(ns)$ and $J(s)=(1-r e(s))^{-1}$.

1. [DampedArc](Goldbach19/DampedArc.lean) keeps the factor $\sqrt{qXT}$ with $T=X|z|$ and $z=X^{-1}-2\pi i(s+b)$ in the exponential estimate. [DampedKernel](Goldbach19/DampedKernel.lean) bounds $|(e^z-1)^{-1}-z^{-1}|$ by 2 for $0<|z|\le 1/2$. The positive-frequency sum is $J(s+b)-1$. [DampedShift](Goldbach19/DampedShift.lean) treats $|s|\le1/64$ and its complement separately. For $X\ge4096$ it obtains $|U(s)|\le A\sqrt{1+X|s|}$ for every real $s$, with $A=C X^{2/3}X^{1/144}$.
2. [DampedEnergy](Goldbach19/DampedEnergy.lean) integrates over $[-1/2,1/2]$ using $|J(s)|\le4X/(1+X|s|)$. It gives $\int|UJ|^2\le4608 A^2 X X^{1/144}$. [DampedPrefix](Goldbach19/DampedPrefix.lean) identifies coefficient $m$ of $UJ$ with $r^m\sum_{j=0}^m a_j$. Bessel therefore bounds the sum of squared partial sums for $m<4X$ by $e^8\int|UJ|^2$.
3. [DampedAbel](Goldbach19/DampedAbel.lean) uses $\psi(1)=0$ and the Lipschitz constant $K$ on $[0,1]$. Summation by parts and Cauchy–Schwarz bound the squared weighted sum by $K^2/X$ times that sum of squares. The exponent is $4/3+3/144=2(65/96)$. [DampedShort](Goldbach19/DampedShort.lean) identifies the weighted sum with the actual discrepancy, including the circular displacement and zero frequency. Continuous differentiability on $[0,1]$ supplies a Lipschitz constant.

The [short-arc theorem](Goldbach19/DampedShort.lean#L100) supplies the first input to [the high-value reduction](Goldbach19.lean#L163). The grid argument supplies the second.

### From high values to the mean square

[ShortArcs](Goldbach19/ShortArcs.lean) proves $|M|\ll H$ outside the short arcs. Choose $B\ge H$ dominating the two pointwise bounds. Then $\min(|D|,|M|)\le B$, so $|MD|^2\le2(|D|^4+B^2|S|^2)$. At $|D|>2B$ one must have $t\in E$ and $|D|\le2|S|$. At all other points $|D|^4\le8B^2(|S|^2+|M|^2)$. [HighMinor](Goldbach19/HighMinor.lean) integrates these estimates using the checked second moments of [the prime sum](Goldbach19/PrimeEnergy.lean) and [the model](Goldbach19/LocalEnergy.lean). The exponents meet exactly at $2(65/96)+1+1/48=19/8$. This suffices for the mean square. The sharper estimate for the mixed term in §7 is a separate question.

## A sufficient count on finite samples

[The grid theorem](Goldbach19.lean#L177) replaces HighFourth by [GridCount](Goldbach19/GridCount.lean#L30), which follows from the critical-block argument below. Take $\delta=\varepsilon/2$. For every sufficiently large integer $X$, choose any shift $t$ on the circle and consider

$$
x_j=t+\frac{j}{4X}\pmod 1,\qquad 0\le j<4X .
$$

Use one set $J$ of indices, a positive $V$ and $P\ge1$. For every $j$ in $J$, require the following properties.

1. $V\le |S(x_j)|<2V$ and $|S(x_j)|>X^{11/16+\delta/2}$.
2. The denominator $q_j$ of the selected centre of order $Q$ satisfies $P\le q_j<2P$.
3. For **every** reduced fraction $a/q$ with $1\le q\le4X$ and $0\le a<q$, the corresponding main term $M_{q,a}(x_j)=\mu(q)T(x_j-a/q)/\varphi(q)$ satisfies $2|M_{q,a}(x_j)|\le |S(x_j)|$.

The estimate, uniform in the shift, the subset and the two ranges, is

$$
\#J\, V^4 \le K_{\psi,\delta}\,(4X) X^{19/8+\delta}.
$$

The grid spacing is $1/(4X)$ even across the seam. For each of those fractions, every discrepancy on the same set lies between $V/2$ inclusive and $3V$ exclusive in absolute value. [Lean proves both facts](Goldbach19/GridGeometry.lean). They describe the geometry available for proving the count. The implication from the count to the integral uses the following separate steps.

* [AllModels](Goldbach19/AllModels.lean) shows that all points of $E$ satisfy property 3 for large $X$. The kernel bound and $q/\varphi(q)\ll q^{1/192}$ give $|M_{q,a}|\ll X^{2/3+1/192}$ simultaneously. The exponent is smaller than $65/96$ by $1/192$. The eventual quantifier is essential. The [finite example at $X=4097$](../verification/stress/README.md#why-model-dominance-has-no-cutoff-at-4096) gives a point of $E$ that fails property 3. This example is checked separately from the Lean proof.
* [PrimeEnergy](Goldbach19/PrimeEnergy.lean) gives $\int |S|^2\le4X\log^2(4X)$. The points at or below the height threshold in property 1 therefore contribute at most $4 X^{19/8+\delta}\log^2(4X)$ to the fourth moment.
* [Levels](Goldbach19/Levels.lean) groups the remaining points by comparable denominators, at a cost of at most $1+\log(4X)/\log 2$. For the heights, remove the interval $[V,2V)$ starting at the current minimum $V$. Every remaining height is at least $2V$, so the count bound for all heights above $V$ costs at most twice the bound for an individual interval. Removing a single minimum at a time then bounds the fourth moment by that bound times the harmonic number of the sample size.
* [GridCount](Goldbach19/GridCount.lean) integrates over the shift. Translation invariance gives $4X$ copies of the integral on the retained set. Dividing by $4X$ cancels the sampling factor. The two logarithms are absorbed by $X^{\varepsilon/2}$, yielding `HighFourth`.

[Exact tests with synthetic heights](../verification/stress/blocks.py) illustrate the half-open intervals, ties and the shift average. The proof of the count uses the arithmetic of the prime sum.

## Critical blocks

Put $Y=4X$. For **every** block above and each $1\le q\le Y$, $T\ge0$, [Block.folded](Goldbach19/FoldedGrid.lean#L102) proves

$$
V^2\,\#\{j\in J:\|q x_j\|_{\mathbb R/\mathbb Z}\le T\}
 \le C_\psi Y(q+YT)\log^4(3Y).
$$

Here the double bars mean distance to the nearest integer. The proof assumes primitive Dirichlet GRH and a $C^1$ cutoff on $[0,1]$. It uses no fourth-moment or block-counting hypothesis. For $T=H/Y$ and $q\le H$ the right side is at most $2C_\psi YH\log^4(3Y)$. This gives the power bound of (2.11) for these samples. The paper obtains two logarithms before absorbing losses.

1. [ExponentialGrid](Goldbach19/ExponentialGrid.lean) uses the [upstream additive estimate](Conjectures/Goldbach/KcDeviationGridMeanSquare/Lemma5Grid.lean#L971) for the exponential weight. It replaces the pole by the positive-frequency part of the geometric series with a uniformly bounded error on the half period. [ReducePhase](Goldbach19/ReducePhase.lean) identifies the principal coefficient on each residue with the coefficient at its reduced centre, including residue zero.
2. [Cumulative](Goldbach19/Cumulative.lean) and [WeightedGrid](Goldbach19/WeightedGrid.lean) convert the bounds on symmetric intervals into an integral against $1/(1+Y\|z\|)$ on the circle. The cost is one logarithm. [GridAbel](Goldbach19/GridAbel.lean) transfers the estimate to the actual smooth cutoff via the energies of damped prefixes.
3. For each residue keep the samples within $T/q$ of its centre. [KernelPacking](Goldbach19/KernelPacking.lean) sums the translated geometric kernels over separated points, costing one more logarithm. [SampleGrid](Goldbach19/SampleGrid.lean) sums over all residues before applying the weighted estimate. [FoldedGrid](Goldbach19/FoldedGrid.lean) proves the inclusion of the folded set in the union. Multiple covers at ties are harmless.
4. [Denominators](Goldbach19/Denominators.lean) takes $T=1/\sqrt Y$ and uses the width of the selected cell. For any selected denominator $q$, the number $N_q$ of observations satisfies $N_q V^2\ll_\psi Y^{3/2}\log^4(3Y)$. For nonempty blocks, both $V^2$ and $|J|V^2/P$ satisfy this same estimate.

For fixed $\delta>0$ and sufficiently large $X$, let $D=X^{3/2+\delta/4}$. Absorbing constants and logarithms gives $V^2\le D$ and $|J|V^2\le PD$ on nonempty blocks. [critical_of_excess](Goldbach19/CriticalCount.lean#L99) proves that if $|J|V^4>X^{27/8+\delta}$, then all the following hold on that block.

* $P>X^{3/8+\delta/2}$ and $|J|>X^{3/8+\delta/2}$.
* $PV^2>X^{15/8+3\delta/4}$ and $V^2\le D$.
* The folded bound holds for all $q,T$ above with $X^{\delta/4}$ in place of $C_\psi\log^4(3Y)$.

These conditions define [Critical](Goldbach19/CriticalCount.lean#L13). They do not require the block to exceed the target. On blocks satisfying these conditions the product argument below gives $|J|V^4\le K(4X)X^{19/8+\delta}$. Under GRH, [grid_of_critical](Goldbach19/CriticalCount.lean#L130) extends the bound to all blocks: a noncritical block already satisfies the target by contraposition.

## Long products

Here $X$ is the scale of the integer interval in Lean, $Y=4X$, and $L$ denotes the product of the left endpoints of the dyadic intervals. Section 3 of the paper calls this length $X$. For the very same $J,t,V,P$ we take the conjugate phase of each observed prime sum. [The expansion](Goldbach19/SignedBoxes.lean) keeps the cutoff on the product of all variables. The [selected piece](Goldbach19/SelectPiece.lean) has $2j$ factors with $1\le j\le40$, and its pairing has modulus at least $|J|V/(C(1+\lfloor\log_2 Y\rfloor)^{80})$. All $j$ truncated Möbius factors have left endpoints at most $\lfloor\sqrt Y\rfloor^{1/16}$.

The coefficient at $n$ vanishes unless $L\le n<2^{2j}L$. The labelled tuple formula bounds its absolute value at positive $n$ by $\tau(n)^{80}\log n$. [Exact discrete Parseval](Goldbach19/GridParseval.lean) holds on every common translate. Restricting the sum of squares to $J$ and applying Cauchy–Schwarz gives [the uniform estimate](Goldbach19/ProductLength.lean#L126) $|J|V^2\le XLX^{\eta/2}$ for every $\eta>0$ and sufficiently large $X$.

Take $\eta=\delta$. If a critical block satisfies $|J|V^4>X X^{19/8+\delta}$, then

$$
LV^2>X^{19/8+\delta/2},\qquad X^{7/8+\delta/4}<L<4X.
$$

The lower bound on $L$ uses $V^2\le X^{3/2+\delta/4}$. [ProductCount](Goldbach19/ProductCount.lean#L28) restricts the bound on $|J|V^4$ to blocks carrying such a product. It is [equivalent to CriticalCount](Goldbach19/ProductCount.lean#L82). The proof uses [critical_of_products](Goldbach19/ProductCount.lean#L66) to pass the estimate back to all critical blocks.

## Counting multipliers

The folded count fixes a multiplier and varies the point. For the other direction, [count_hits](Goldbach19/Multipliers.lean#L178) fixes a point $x$ on the circle. Put $S=\{1\le m\le M : \|mx\|\le s\}$ for positive $M,s$, where the norm is distance to the nearest integer. For $Y\ge0$, suppose $m+Y\|mx\|\ge H>0$ for all $m\in S$. Then

$$
|S|\le 10Ms+4(M+Ys)/H.
$$

For nonempty $S$, write $e_m$ for the signed displacement of $mx$ from the nearest integer. Minimize $G=qs+M|e_q|$ over $q\in S$. The determinant $qe_m-me_q$ is integral and belongs to $[-G,G]$. Distinct multipliers with equal determinant differ by at least $q$, since a smaller difference would itself be a hit of lower cost. Their projected coordinates $ms+M e_m$ for $e_q\ge0$ and $ms-M e_m$ for $e_q<0$ lie in $[-Ms,2Ms]$ and are $G$-separated. Counting both the integers and the points over each one gives $|S|G\le(2G+1)(G+3Ms)$. Now use $G\le2Ms$, $H\le M+Ys$ and $MsH\le(M+Ys)G$.

At a [critical observation](Goldbach19/Multipliers.lean#L223-L244) take $Y=4X$, $M\le Y$. The given point belongs to its own folded set at radius $\|mx\|$. Its contribution yields $H=V^2/(X^{\delta/4}Y)$. The [multiplier bound](Goldbach19/Multipliers.lean#L236) now enters the proof of the next reduction.

## Individual factor lengths

For a zeta or logarithm factor, let $W$ be the left endpoint of its dyadic interval. Let $L$ be the product of all left endpoints. The [uniform estimate](Goldbach19/FlatLength.lean#L109) proves for any $\eta>0$ and all sufficiently large $X$ that

$$
W V\le L X^\eta .
$$

It applies to every such factor of every ProductBlock, with a single threshold. The argument keeps the original cutoff on the product. [Separating one variable](Goldbach19/Rectangle.lean) leaves coefficients on integers $m\le 2^{80}L/W$. [Abel summation](Goldbach19/FlatAtom.lean#L103) bounds the inner sum by a logarithm times $\min(W,\|mx\|^{-1})$, with value $W$ at a zero of the norm. Summing the [dyadic bounds](Goldbach19/CapSum.lean#L61) and using the signed pairing gives, with $d=\min(\eta/2,1/32)$,

$$
WV\le X^d\big(L+W X^{2+\delta/4}/V^2\big).
$$

Since $2V>X^{11/16+\delta/2}$, the second term including $X^d$ is at most $WV/2$ eventually. Also $2X^d\le X^\eta$ eventually. These two inequalities yield the stated estimate.

Take $\eta=\delta/16$. From $L<4X$ we get [the width restriction](Goldbach19/FlatCount.lean#L35) $W\le X^{5/16-\delta/4}$ for large $X$. There are $j$ zeta or log factors in total, including the single log. The $j$ Möbius factors each have width at most $X^{1/16}$ for $X\ge4$. If $j\le2$, multiplying the widths gives at most $X^{3/4}$, contradicting $L>X^{7/8+\delta/4}$.

[FlatCount](Goldbach19/FlatCount.lean#L92) restricts the same bound on $|J|V^4$ to $3\le j\le40$ and both inequalities for every zeta or log factor. For a nonincreasing cutoff and positive loss, [products_iff_flat](Goldbach19/FlatCount.lean#L111) shows that this is equivalent to ProductCount. Both the [mean-square argument](Goldbach19.lean#L244) and the [deviation argument](Goldbach19.lean#L258) use this equivalence.

## Narrow products

The finite [orbit argument](Goldbach19/OrbitPairs.lean) bounds the number of pairs with small phase difference by a count of simultaneous returns. This works with repeated sample values. A [weighted bilinear estimate](Goldbach19/WeightedPair.lean) retains the same phases for every factor. Monotonicity of the cutoff reduces each inner sum to a prefix, and a dyadic decomposition bounds the energy of all chosen prefixes.

For a zeta or log atom of width $W\ge X^{1/4}$, [quarter_eventually](Goldbach19/QuarterAtom.lean) proves the required fourth-power estimate on the whole block for sufficiently large $X$. Equality at the threshold is included. Each restricted Möbius width is at most $X^{1/24}$ for large $X$. Three pairs of factors below the thresholds give $L\le X^{7/8}$, contradicting the long-product condition. This leaves $4\le j\le40$.

For the same cutoff and any positive loss, [flat_iff_narrow](Goldbach19/NarrowCount.lean) gives an equivalence between FlatCount and NarrowCount. See also [the finite calculation](../research/guides/08.md). The earlier proof stopped here. The new [narrow_iff_five](Goldbach19/FiveCount.lean) reduces NarrowCount to FiveCount.

## The five-factor count

Put $T=(4X)^{1/8}$. Suppose $|J|V^4>X^{27/8+\delta}$ on a narrow block at sufficiently large $X$. The [grouped bilinear estimate](Goldbach19/GroupTest.lean) forces a [width gap](Goldbach19/WidthGap.lean): every subproduct of widths $U\le T^3$ satisfies $U^4<L$. By [five_of_gap](Goldbach19/FiveBlock.lean), exactly five individual widths exceed $T$. They are zeta or log factors. This does **not** mean $j=5$: the other factors, including all restricted Möbius factors, stay in the residual product.

1. [Prime slicing](Goldbach19/PrimeSlice.lean) and [screening](Goldbach19/ScreenSlice.lean) preserve the signed sum on the original observations. [excess_table](Goldbach19/ExcessTable.lean) produces a dyadic prime band $[S,2S)$ and finite scale parameters. Here $Q=\sqrt{4X}$ is real, not the integer Farey order. The [table](Goldbach19/SampleTable.lean) bins $p x_j$ modulo one for every $j\in J$ and every prime $p$ in the band into $K=\lceil1024(4X/S)\rceil$ cells. The sum of squared cell occupancies is at least $2^{227}|J|S^2Q^{-u}$.
2. [Pruning](Goldbach19/TrimJoinRetained.lean) gives a retained table with two-cell uniqueness. [Graph selection](Goldbach19/LiftGraph.lean) uses one label pair for the degree and path estimates. [ActualSystem](Goldbach19/ActualSystem.lean) realizes the graph using lifts of the observations, integer offsets and the folded bound. [RichBounds](Goldbach19/RichBounds.lean) accounts for discarded paths and bounds the retained paths by denominator rows.
3. For the density-adjusted parameters of this graph, [retained_row](Goldbach19/ActualRetained.lean) makes the sum of the two normalized row terms at least $1/8$. At the same scales, [row_small](Goldbach19/RowContradiction.lean) makes that sum strictly less than $1/8$, using the actual cubic threshold $S^3$. Thus [no_dense_table](Goldbach19/FiveTheorem.lean) contradicts the energy lower bound.

Consequently [five_bound and five_count](Goldbach19/FiveTheorem.lean) give $|J|V^4\le X^{27/8+\delta}$, i.e. $K=1/4$ in the normalization of `FiveCount`. This theorem takes only a cutoff, its monotonicity on $[0,\infty)$ and $\delta>0$. The folded inequalities are part of the critical block definition. GRH is used to establish them for the original samples, not as an additional input to `five_count`.

## A fixed smooth cutoff

[fixed_cutoff](Goldbach19.lean#L325) chooses $\psi(x)=\operatorname{smoothTransition}(2-2x)$. The transition in Mathlib is smooth, nondecreasing, zero up to 0 and one from 1 onward. Lean verifies both constant ranges, monotonicity on the nonnegative half-line and $C^1$ regularity on $[0,1]$. The final theorem applies [paper_bounds_of_grh_and_five](Goldbach19.lean#L296) with this witness and the proved count.

The earlier [Concrete.lean](checks/Concrete.lean) uses finite polynomials on $0\le n<4X$ and identifies its explicit count with CriticalCount. Omitting the count from that particular application leaves a goal. This tests the earlier interface, not the type of `paper_bounds_of_grh`.

<a id="missing-analytic-and-combinatorial-steps"></a>

## Comparison with the paper

The proof establishes the two conclusions without reproducing every intermediate estimate. In §2 it transfers the [upstream exponential-weight estimate](Conjectures/Goldbach/KcDeviationGridMeanSquare/Lemma5Grid.lean#L971) to the samples instead of invoking the smooth-weight derivative estimate of Lemma 2.1. See the [source and license](README.md#source-of-the-external-dependency).

For §§3–6 the finite argument uses [PathArithmetic](Goldbach19/PathArithmetic.lean) and [GraphBounds](Goldbach19/GraphBounds.lean) on actual incidences. The earlier [Params.fourth_bound](Goldbach19/EndpointPowers.lean#L317) concerns limiting exponents, not an integral. The integral bound comes from [high_of_grid](Goldbach19/GridCount.lean#L170) and [fourth_of_high](Goldbach19/HighMinor.lean#L170). The resulting mixed estimate suffices for §7 without claiming the sharper separate bound there.

## Statement and replay checks

* [ChainAuditStatement](checks/ChainAuditStatement.lean) with `STATEMENT_MODE=grh` compares the complete theorem type with the GRH-only contract, distinguishing it from the cutoff and five-count contracts. An axiom list alone cannot detect an extra hypothesis.
* [ExplicitEndpoint](checks/ExplicitEndpoint.lean) checks the exact type and proves equivalence with an explicit strip hypothesis, a positive-phase series over positive moduli and the ordinary two-prime predicate with a real upper limit. It also checks the Euler product normalization and both exponents.
* [ChainAudit](checks/ChainAudit.lean) with `CHAIN_AUDIT_ROOT=CombinedAudit.paper_bounds_of_grh` traverses the compiled proof. It found 2,305 declarations in `Goldbach19` and `Conjectures`, including 1,871 theorem targets. The full dependency closure uses only `propext`, `Classical.choice` and `Quot.sound`. GRH is a hypothesis of the theorem, not an added axiom.

The [replay procedure](../verification/REPLAY.md) and [GRH verification record](../verification/lean/grh.log) distinguish this traversal from checking exported proof terms. Both Lean checker modes, nanoda and lean4lean accepted the export. The paranoid Lean checker and lean4lean rejected a deliberately corrupted root proof. These checks concern the specified root and its dependencies, not every declaration in the repository.
