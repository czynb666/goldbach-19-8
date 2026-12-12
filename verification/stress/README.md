# Additional finite tests

Run `python3 verify.py --stress` from the repository root. The command runs the six original programs, then the twelve programs in this directory. The [log](../stress.log) includes both sets. The first nine checks were designed against [v1.0.0](https://github.com/czynb666/goldbach-19-8/tree/v1.0.0). A test exercises the indicated identities or finite cases. It cannot prove an asymptotic estimate or certify the analytic argument.

| Program | What to check |
|---|---|
| [folded.py](folded.py) | Exact unit-group fibres, circular distances including ties, multiplicities of residue covers and the strict critical inequalities |
| [blocks.py](blocks.py) | Exact rational tests of translated grids, half-open height and denominator ranges, fourth-moment summation and strict peak cutoffs. Includes synthetic heights and a separate integer check of 8,194 Mangoldt prefixes at a single rational point. |
| [selector.py](selector.py) | Checks the current Lean selector at half-open mediant boundaries, the signed packing on either side, and exact short-arc thresholds. All comparisons use rational arithmetic. |
| [grid.py](grid.py) | Fourier normalization and nonunit terms. This test uses floating-point complex exponentials and a sine kernel. The last few digits can vary. |
| [grouping.py](grouping.py) | Möbius cutoff, prime extraction and grouping with exact arithmetic. |
| [samples.py](samples.py) | Sample exponents, nonunit projections, collisions and repeated labels. |
| [graph.py](graph.py) | Pruning, label incidences, projections and exponent constraints. |
| [lattice.py](lattice.py) | Ranks, integer lifts, denominator reduction and the determinant in a row. |
| [paths.py](paths.py) | Signs, common denominators, deletion and rotation of ordered pairs of paths. |
| [records.py](records.py) | A finite irregular graph at each of four moduli. Count the rotated objects that leave the selected class. |
| [exponents.py](exponents.py) | Test the bounds at vertices of the parameter region and the loss when incidence information is discarded. |
| [transfer.py](transfer.py) | Endpoints of Farey cells, circular wraparound, reduction of residues and tails including divisors larger than the cutoff. |

## Why the full row matters

Of 1,688 rotations in the four examples in `records.py`, 876 fall outside the selected endpoint class. In the [separate star example](../v1/logic.py) a bound using only selected paths gives an upper estimate of 8,606,711,808 for a quantity equal to 17,179,869,184. The full row bound holds. Check the domain of the cap in [RowFamily](../../lean/Goldbach19/RowFamily.lean) when applying the counting argument.

The tests deliberately include repeated vertices and labels. The presence of a case in the tests does not assert that it occurs at the relevant density for any prime sum.

## Why model dominance has no cutoff at 4096

[Short-arc uniqueness](../../lean/Goldbach19/HighMinor.lean) holds for $X>4096$. [Simultaneous domination of all main terms](../../lean/Goldbach19/AllModels.lean) instead holds for sufficiently large $X$. The second threshold cannot simply be set to 4097. The following is a finite check with a mathematical argument, separate from the Lean proofs.

Take $X=4097$, $Y=4X=16388$ and $\theta=1/30$. The selected centre is $1/30$, with displacement zero, $\mu(30)=-1$ and $\varphi(30)=8$. For every $1\le q\le X^{1/3}$ we have $q\le16$, hence the distance from $q/30$ to the nearest integer is at least $1/30>X^{-2/3}$. There is no short label at this point.

Write $S_n=\sum_{m=1}^n\Lambda(m)e(m/30)$ with $e(u)=\exp(2\pi i u)$. For every $Y/2\le n<Y$, [blocks.py](blocks.py) checks integer bounds that imply

$$
-\operatorname{Re} S_n > n/16,\qquad |S_n|<n/4.
$$

To see the error allowance, use $z=(978148+207912i)/10^6$ and compute its first 30 powers starting at exponent zero. The script encloses the sine and cosine using the exact values for the angle $72^\circ-60^\circ$. Thus $|z-e(1/30)|<2\cdot10^{-6}$ and the errors of the powers are below $10^{-4}$. For a prime power $p^a<Y$, the integer $\lfloor\log_2(p^{256})\rfloor$ divided by 256 approximates $\log_2 p$ within $1/256$. Since $p<2^{15}$, the total error in each coordinate of $S_n/(n\log 2)$ is below $1/160$. The computed real part lies strictly between $-1/5$ and $-3/20$, and the imaginary part has magnitude less than $1/60$. The displayed inequalities follow from $1/2<\log 2<1$.

For any nonincreasing cutoff with the two specified constant ranges, $w_n=\psi(n/Y)-\psi((n+1)/Y)$ is nonnegative, supported on those 8,194 indices and sums to one. Summation by parts gives $S(\theta)=\sum_n w_n S_n$ and $T(0)=\sum_n w_n n\ge Y/2$. Consequently

$$
X^{65/96}<512<T(0)/16<|S(\theta)|<T(0)/4=2|M_{30,1}(\theta)|.
$$

The point belongs to the set used in HighFourth yet fails the dominance condition in GridCount. This is consistent with the eventual quantifier in the formal reduction.
