# A mean-square estimate for the binary Goldbach problem under Dirichlet GRH

[Read the manuscript](paper/goldbach-19-8.pdf) · [TeX source](paper/main.tex) · [Lean 4 checks](lean/README.md) · [Reproduction instructions](#reproducing-the-checks)

[中文核读指南](review/READING-zh.md) · [Recheck of v1.0.0](verification/v1/README.md)

**AI tools**  GPT, Claude, Gemini

**Co-authors with equal standing**, in display order

| Co-author | Affiliation |
|---|---|
| [Tianbao Zhou](https://orcid.org/0009-0003-8457-0296) | Peking University, Jiandu Tech |
| Lutong Zou | Harvard University, Jiandu Tech |
| [Kairui Yang](https://orcid.org/0009-0005-6853-9998) | Peking University, Jiandu Tech |

## What is claimed

For $R(n)=\sum_{j+k=n,\ j,k\ge1}\Lambda(j)\Lambda(k)$ and the Hardy–Littlewood singular series $\mathfrak S(n)$, the manuscript gives a proposed proof under the generalized Riemann hypothesis for Dirichlet $L$-functions of

$$
\sum_{X<n\le2X}|R(n)-n\mathfrak S(n)|^2\ll_\varepsilon X^{19/8+\varepsilon}.
$$

The estimate would imply $O_\varepsilon(X^{3/8+\varepsilon})$ exceptions to binary Goldbach among the even numbers from 4 to $X$. The proof uses a fourth moment of a smooth Farey discrepancy, a bilinear estimate on the original observations, and a count of labelled two-step paths in rational grids. The loss $\varepsilon$ is arbitrary.

**The Lean proof of the main estimate from Dirichlet GRH remains open.** For the paper's nonincreasing cutoff, Lean proves the coefficient error and the model extension bound $\int|M_0^2-G|^2\ll_\eta X^{2+\eta}$ for every $\eta>0$. The [two remaining bounds](verification/lean/scope.log#L186-L209) concern $\int |D|^4$ and $\int|M_0D|^2$. A [second sufficient pair of hypotheses](verification/lean/scope.log#L228-L286) uses a short-arc error estimate and the large values of the actual prime sum on the minor arcs. See [what remains open](lean/STATUS.md).

**Verification status.** AI systems generated the arguments and the manuscript. The human authors have not checked any part of the proof for mathematical correctness. Independent mathematical review is welcome. The analytic proof is written in the manuscript. Selected implications and finite lemmas have been checked in Lean. The original exceptional-set implication assumes the displayed mean-square bound. Lean proves the Fourier transfer from four analytic bounds. With unrestricted witnesses their existence is [equivalent to the original hypothesis](lean/Goldbach19/FourierScope.lean) up to constants. Lean also checks the finite Heath-Brown identity, the aggregation of row counts and the Fourier coefficients of the extended model. The repository makes no claim of a fully formalized proof of the main theorem, an unconditional result, or a solution of the binary Goldbach conjecture.

## Bibliography

The [source index](paper/anc/references.tsv) follows the 57 references in citation order. It gives the publication link, a source consulted and a short explanation of the comparison or method. Five recent works are marked as preprints. The cited exceptional-set bounds address a different quantity from the sum of squared errors in Theorem 1.1.

## Reproducing the checks

* Run `python3 verify.py` to reproduce the integer and rational test cases with Python's standard library. The [finite test log](verification/finite.log) records the tested ranges.
* Run `python3 verify.py --stress` for [ten additional tests](verification/stress/README.md) of grid, graph and transfer arguments.
* Run `python3 verify.py --paper` with a standard pdfLaTeX installation to compile the paper in a fresh directory and check its references. From inside the source archive the document entry point is `main.tex`.
* [Replay the proof terms](verification/REPLAY.md) with Lean's checkers, Lean4Lean and Nanoda. See the [dependency report](verification/lean/dependencies.log#L152) and [a worked example at frequency five](lean/checks/CheckAtFive.lean).
* See the [Lean build and theorem inventory](lean/README.md) for the pinned toolchain, the exact dependency source and how to reproduce the checks. See [verification](verification/README.md) for the scope of the evidence.

## Redistribution

The original material is released under [CC BY 4.0](LICENSE). The Goldbach project dependency and the portions adapted from it retain their [Apache 2.0 terms](lean/Conjectures/LICENSE). The public TeX source archive includes the finite tests as ancillary files. The Lean sources and their check logs are distributed here.
