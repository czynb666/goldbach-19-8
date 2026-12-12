# A mean-square estimate for the binary Goldbach problem under Dirichlet GRH

[Read the manuscript](paper/goldbach-19-8.pdf) · [TeX source](paper/main.tex) · [Lean 4 proof](lean/Goldbach19.lean#L341) · [Reproduction instructions](#reproducing-the-checks)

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

For $R(n)=\sum_{j+k=n,\ j,k\ge1}\Lambda(j)\Lambda(k)$ and the Hardy–Littlewood singular series $\mathfrak S(n)$, we prove under the generalized Riemann hypothesis for primitive Dirichlet $L$-functions that

$$
\sum_{X<n\le2X}|R(n)-n\mathfrak S(n)|^2\ll_\varepsilon X^{19/8+\varepsilon}.
$$

The estimate implies $O_\varepsilon(X^{3/8+\varepsilon})$ exceptions to binary Goldbach among the even numbers from 4 to $X$. The proof uses a fourth moment of a smooth Farey discrepancy, a bilinear estimate on the original observations, and a count of labelled two-step paths in rational grids. The loss $\varepsilon$ is any positive real number.

The exceptional-set exponent is weaker than bounds reported by [Droll](https://hexagonmath.org/pdf/2611.01394v1#page=2) and [Alpha Squared Labs](https://github.com/alpha-squared-labs/Lean-Goldbach/blob/a6bda044bbd8c179aca1031c19e93a379beed934/LeanGoldbach/CubeRootExceptionalSet.lean#L203-L214). The object of the paper is the full squared error. In particular, it controls [deviations of either sign](lean/Goldbach19.lean#L352) even at integers with many representations. See [the comparison of the estimates](review/PRIOR-WORK.md).

## Formal proof

**[CombinedAudit.paper_bounds_of_grh](lean/Goldbach19.lean#L341) proves both bounds from [primitive Dirichlet GRH](lean/Goldbach19/DampedArc.lean#L17) and positive $\varepsilon$.** It chooses the cutoff internally. The [explicit statement](lean/checks/ExplicitEndpoint.lean#L219) spells out the zero condition, positive-modulus Ramanujan series, all integer arguments in the real dyadic interval and the ordinary two-prime predicate.

The [five-factor theorem](lean/Goldbach19/FiveTheorem.lean) discharges the last counting premise. An excess forces a [dense table of prime dilations](lean/Goldbach19/ExcessTable.lean). After [pruning](lean/Goldbach19/TrimJoinRetained.lean), the [selected graph](lean/Goldbach19/LiftGraph.lean#L55) yields a [lower bound](lean/Goldbach19/ActualRetained.lean) incompatible with the [two row exponents](lean/Goldbach19/RowContradiction.lean). Earlier conditional interfaces are retained as intermediate results.

**Verification status.** [Four replay programs accepted the same proof export](verification/lean/grh.log). Its only logical axioms are `propext`, `Classical.choice` and `Quot.sound`. GRH is an explicit premise, not a proved theorem. The formal argument and the exposition use different intermediate estimates. AI systems generated the arguments and the manuscript. Human mathematical review is pending. This is not an unconditional proof or a solution of the binary Goldbach conjecture.

## Research archive

The [research archive](research/README.md) includes [corrected arguments and failed approaches](research/guides/README.md), [research notes and historical code](research/catalog/README.md), and [agent assignments and responses](research/exchanges/README.md). The guides are in Chinese. The notes retain their original languages. Some earlier claims were subsequently refuted. See the [current formal status](lean/STATUS.md) and the [two-edge calculation](research/examples/selector.py).

## Bibliography

The [source index](paper/anc/references.tsv) follows the 58 references in citation order. It gives the publication link, a source consulted and a short explanation of the comparison or method. Five recent works are marked as preprints. The cited exceptional-set bounds address a different quantity from the sum of squared errors in Theorem 1.1.

## Reproducing the checks

* Run `python3 verify.py` to reproduce the integer and rational test cases with Python's standard library. The [finite test log](verification/finite.log) records the tested ranges.
* Run `python3 verify.py --stress` for [twelve additional tests](verification/stress/README.md) of grid, graph and transfer arguments.
* Run `python3 verify.py --paper` with a standard pdfLaTeX installation to compile the paper in a fresh directory and check its references. From inside the source archive the document entry point is `main.tex`.
* [Replay the proof terms](verification/REPLAY.md) with Lean's checkers, Lean4Lean and Nanoda. The [dependency walk](lean/checks/ChainAudit.lean) starts at the main theorem and follows types and proof bodies.
* See the [Lean build and theorem inventory](lean/README.md) for the pinned toolchain, the exact dependency source and how to reproduce the checks. See [verification](verification/README.md) for the scope of the evidence.

## Redistribution

The original material is released under [CC BY 4.0](LICENSE). The Goldbach project dependency and the portions adapted from it retain their [Apache 2.0 terms](lean/Conjectures/LICENSE). The public TeX source archive includes the finite tests as ancillary files. The Lean sources and their check logs are distributed here.
