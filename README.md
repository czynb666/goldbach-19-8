# A mean-square estimate for the binary Goldbach problem under Dirichlet GRH

[Read the manuscript](paper/goldbach-19-8.pdf) · [TeX source](paper/main.tex) · [Lean 4 checks](lean/README.md) · [Reproduction instructions](#reproducing-the-checks)

[中文核读指南](review/READING-zh.md) · [Recheck of v1.0.0](verification/v1/README.md)

**AI tools**  GPT, Claude, Gemini

**Authors** in display order. The first three share equal authorship.

| Author | Affiliation |
|---|---|
| [Tianbao Zhou](https://orcid.org/0009-0003-8457-0296) | Peking University |
| [Lutong Zou](https://orcid.org/0009-0006-5738-5345) | Harvard University |
| [Kairui Yang](https://orcid.org/0009-0005-6853-9998) | Peking University |
| [Xu Miao](mailto:miaoxu@zetyun.com) | DataCanvas Inc. |
| [Tong Yang](https://orcid.org/0000-0003-2402-5854) | Peking University |

**Corresponding author** [Tong Yang](mailto:yangtong@pku.edu.cn) · yangtong@pku.edu.cn

## What is claimed

For $R(n)=\sum_{j+k=n,\ j,k\ge1}\Lambda(j)\Lambda(k)$ and the Hardy–Littlewood singular series $\mathfrak S(n)$, the manuscript gives a proposed proof under the generalized Riemann hypothesis for Dirichlet $L$-functions of

$$
\sum_{X<n\le2X}|R(n)-n\mathfrak S(n)|^2\ll_\varepsilon X^{19/8+\varepsilon}.
$$

The estimate would imply $O_\varepsilon(X^{3/8+\varepsilon})$ exceptions to binary Goldbach among the even numbers from 4 to $X$. The proof uses a fourth moment of a smooth Farey discrepancy, a bilinear estimate on the original observations, and a count of labelled two-step paths in rational grids. The loss $\varepsilon$ is arbitrary.

The exceptional-set exponent is weaker than bounds reported by [Droll](https://hexagonmath.org/pdf/2611.01394v1#page=2) and [Alpha Squared Labs](https://github.com/alpha-squared-labs/Lean-Goldbach/blob/a6bda044bbd8c179aca1031c19e93a379beed934/LeanGoldbach/CubeRootExceptionalSet.lean#L203-L214). The object of the paper is the full squared error. In particular, it would control [deviations of either sign](verification/lean/scope.log#L912-L926) even at integers with many representations. See [the comparison of the estimates](review/PRIOR-WORK.md).

**The 19/8 estimate remains open in Lean under Dirichlet GRH.** The [most restricted implication](verification/lean/narrow.log#L47-L59) assumes a [count on products of order 4 through 40](verification/lean/narrow.log#L1-L17) in addition to primitive Dirichlet GRH, the cutoff hypotheses and a positive $\varepsilon$. The finite count still needs a proof.

For the smooth nonincreasing cutoff, Lean proves the [short-arc estimate](lean/Goldbach19/DampedShort.lean), the model coefficient and extension bounds, and a [folded count](lean/Goldbach19/FoldedGrid.lean) on every translate of the same grid. It [excludes noncritical blocks](lean/Goldbach19/CriticalCount.lean#L99) using these estimates. It then selects a single Heath-Brown product on that same block, with the original complex phases. The [length estimate](lean/Goldbach19/ProductCount.lean#L35) rules out short products. An [estimate for each zeta or log factor](lean/Goldbach19/FlatLength.lean#L109) rules out orders one and two. The [bilinear estimate](lean/Goldbach19/QuarterAtom.lean) excludes order three and any such factor of width at least $X^{1/4}$. See [the remaining argument](lean/STATUS.md#narrow-products), [the proof dependencies](verification/lean/dependencies.log#L2079-L2340) and [the missing hypothesis](verification/lean/missing-count.log).

[An explicit check](verification/lean/concrete.log#L1-L66) fixes a smooth cutoff and writes both the prime sum and the principal term as finite polynomials. Removing the count from this proof leaves [exactly one missing argument](verification/lean/without-count.log).

**Verification status.** AI systems generated the arguments and the manuscript. Human review of the mathematical arguments is pending. Independent mathematical review is welcome. The analytic proof is written in the manuscript. Selected implications and finite lemmas have been checked in Lean. The original exceptional-set implication assumes the displayed mean-square bound. Lean proves the Fourier transfer from four analytic bounds. With unrestricted witnesses their existence is [equivalent to the original hypothesis](lean/Goldbach19/FourierScope.lean) up to constants. Lean also checks the finite Heath-Brown identity, the aggregation of row counts and the Fourier coefficients of the extended model. The repository makes no claim of a fully formalized proof of the main theorem, an unconditional result, or a solution of the binary Goldbach conjecture.

## Research archive

The [research archive](research/README.md) includes [corrected arguments and failed approaches](research/guides/README.md), [research notes and historical code](research/catalog/README.md), and [agent assignments and responses](research/exchanges/README.md). The guides are in Chinese. The notes retain their original languages. Some earlier claims were subsequently refuted. See the [current formal status](lean/STATUS.md) and the [two-edge calculation](research/examples/selector.py).

## Bibliography

The [source index](paper/anc/references.tsv) follows the 58 references in citation order. It gives the publication link, a source consulted and a short explanation of the comparison or method. Five recent works are marked as preprints. The cited exceptional-set bounds address a different quantity from the sum of squared errors in Theorem 1.1.

## Reproducing the checks

* Run `python3 verify.py` to reproduce the integer and rational test cases with Python's standard library. The [finite test log](verification/finite.log) records the tested ranges.
* Run `python3 verify.py --stress` for [twelve additional tests](verification/stress/README.md) of grid, graph and transfer arguments.
* Run `python3 verify.py --paper` with a standard pdfLaTeX installation to compile the paper in a fresh directory and check its references. From inside the source archive the document entry point is `main.tex`.
* [Replay the proof terms](verification/REPLAY.md) with Lean's checkers, Lean4Lean and Nanoda. See the [dependency report](verification/lean/dependencies.log#L759) and [a worked example at frequency five](lean/checks/CheckAtFive.lean).
* See the [Lean build and theorem inventory](lean/README.md) for the pinned toolchain, the exact dependency source and how to reproduce the checks. See [verification](verification/README.md) for the scope of the evidence.

## Redistribution

The original material is released under [CC BY 4.0](LICENSE). The Goldbach project dependency and the portions adapted from it retain their [Apache 2.0 terms](lean/Conjectures/LICENSE). The public TeX source archive includes the finite tests as ancillary files. The Lean sources and their check logs are distributed here.
