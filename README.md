# A mean-square estimate for the binary Goldbach problem under Dirichlet GRH

[Paper (PDF)](paper/goldbach-19-8.pdf) · [Lean 4 theorem](lean/Goldbach19.lean#L341) · [File list](#file-list) · [Reproduce the checks](#reproducing-the-checks) · [中文核读指南](review/READING-zh.md)

**Conditional result.** Assuming the generalized Riemann hypothesis for primitive Dirichlet characters, we obtain a mean-square exponent of 19/8 + ε and an exceptional-set exponent of 3/8 + ε for every ε > 0. The Lean proof verifies this implication. It does not prove GRH or the binary Goldbach conjecture.

**Open research materials.** We publish the manuscript source, the Lean proof with pinned dependencies, and the scripts and logs for checking both. The [research archive](research/README.md) also preserves failed approaches, counterexamples and corrections. The [complete file list](FILES.txt) covers every tracked file in this revision.

## Authors

The first three authors share equal authorship. Tong Yang is the [corresponding author](mailto:yangtong@pku.edu.cn).

| Author | Affiliation | ORCID or email |
| --- | --- | --- |
| Tianbao Zhou | Peking University | [0009-0003-8457-0296](https://orcid.org/0009-0003-8457-0296) |
| Lutong Zou | Harvard University | [0009-0006-5738-5345](https://orcid.org/0009-0006-5738-5345) |
| Kairui Yang | Peking University | [0009-0005-6853-9998](https://orcid.org/0009-0005-6853-9998) |
| Zihan Wang | University of Chinese Academy of Sciences | [wangzihan263@mails.ucas.ac.cn](mailto:wangzihan263@mails.ucas.ac.cn) |
| Xu Miao | DataCanvas Inc. | [miaoxu@zetyun.com](mailto:miaoxu@zetyun.com) |
| Tong Yang | Peking University | [0000-0003-2402-5854](https://orcid.org/0000-0003-2402-5854) |

**AI tools:** GPT, Claude and Gemini. AI systems generated the arguments and manuscript. Human mathematical review is pending. See [citation metadata](CITATION.cff) and [provenance](paper/anc/provenance.json).

## File list

[FILES.txt](FILES.txt) lists all **3,374 tracked files**, one repository-relative path per line. The table gives starting points for reading, checking and reusing the work.

| Location | Files | Contents and entry points |
| --- | ---: | --- |
| [paper/](paper/) | 20 | [PDF](paper/goldbach-19-8.pdf), [main TeX file](paper/main.tex), [sections](paper/src/), [58 references](paper/anc/references.tsv) and six finite checks |
| [lean/](lean/) | 238 | [Main theorem](lean/Goldbach19.lean#L341), [206 supporting modules](lean/Goldbach19/), [statement and dependency checks](lean/checks/), [toolchain](lean/lean-toolchain) and [dependency versions](lean/lake-manifest.json) |
| [verification/](verification/) | 42 | [Replay script](verification/replay.py), [1,871 theorem targets](verification/lean/grh-targets.txt), [checker logs](verification/lean/grh.log), [stress tests](verification/stress/README.md) and [v1.0.0 recheck](verification/v1/README.md) |
| [research/](research/) | 3,066 | [Research guides](research/guides/README.md), [catalogue](research/catalog.jsonl), [handoffs](research/exchanges.jsonl), [examples](research/examples/) and [SHA-256 checksums](research/SHA256SUMS) |
| [review/](review/) | 2 | [Comparison with prior work](review/PRIOR-WORK.md) and [Chinese reading guide](review/READING-zh.md) |
| Repository root | 6 | [README](README.md), [file list](FILES.txt), [verification driver](verify.py), [citation](CITATION.cff), [license](LICENSE) and [ignore rules](.gitignore) |

## What is claimed

Let Λ be the von Mangoldt function and let $`\mathfrak{S}(n)`$ denote the Hardy–Littlewood singular series. The ordered convolution, including prime powers, is

```math
R(n) = \sum_{k=1}^{n-1} \Lambda(k)\Lambda(n-k).
```

Under Dirichlet GRH, for every ε > 0 and every real X ≥ 2, we prove

```math
\sum_{X < n \le 2X} \left|R(n)-n\mathfrak{S}(n)\right|^2
\ll_{\varepsilon} X^{19/8+\varepsilon}.
```

Consequently, at most $`O_{\varepsilon}(X^{3/8+\varepsilon})`$ even integers from 4 to X fail to be sums of two primes. The proof uses a fourth moment of a smooth Farey discrepancy, a bilinear estimate on the original observations, and a count of labelled two-step paths in rational grids.

The exceptional-set exponent is weaker than bounds reported by [Droll](https://hexagonmath.org/pdf/2611.01394v1#page=2) and [Alpha Squared Labs](https://github.com/alpha-squared-labs/Lean-Goldbach/blob/a6bda044bbd8c179aca1031c19e93a379beed934/LeanGoldbach/CubeRootExceptionalSet.lean#L203-L214). The object of the paper is the full squared error. In particular, it controls [deviations of either sign](lean/Goldbach19.lean#L352) even at integers with many representations. See [the comparison of the estimates](review/PRIOR-WORK.md).

## Formal proof

[`CombinedAudit.paper_bounds_of_grh`](lean/Goldbach19.lean#L341) requires [primitive Dirichlet GRH](lean/Goldbach19/DampedArc.lean#L17) and ε > 0. It chooses the cutoff internally. The [explicit statement](lean/checks/ExplicitEndpoint.lean#L219) spells out the zero condition, positive-modulus Ramanujan series, all integer arguments in the real dyadic interval and the ordinary two-prime predicate.

The [five-factor theorem](lean/Goldbach19/FiveTheorem.lean) discharges the last counting premise. An excess forces a [dense table of prime dilations](lean/Goldbach19/ExcessTable.lean). After [pruning](lean/Goldbach19/TrimJoinRetained.lean), the [selected graph](lean/Goldbach19/LiftGraph.lean#L55) yields a [lower bound](lean/Goldbach19/ActualRetained.lean) incompatible with the [two row exponents](lean/Goldbach19/RowContradiction.lean). Earlier conditional interfaces are retained as intermediate results.

**Verification status.** [Four checker runs accepted the same proof export](verification/lean/grh.log). The only logical axioms were `propext`, `Classical.choice` and `Quot.sound`. Two [negative controls](verification/REPLAY.md#negative-control) rejected an altered proof. The checks cover the formal theorem and its dependencies. The exposition uses different intermediate estimates in places.

## Research archive

The [catalogue](research/catalog/README.md) indexes **2,885 files**: 1,791 notes, 652 task briefs and 442 historical source files preserved as text. The separate [handoff index](research/exchanges/README.md) covers **663 project exchanges**. These records overlap with the catalogue and are not additional proof results.

The archive is a curated snapshot. Some early claims were later refuted. Start with the [corrections](research/guides/00.md), rerun the [two-edge example](research/examples/selector.py), or use the [current proof guide](lean/STATUS.md) to check the final argument. The guides are in Chinese and the notes retain their original languages.

## Bibliography

The [source index](paper/anc/references.tsv) follows the 58 references in citation order. It gives the publication link, a source consulted and a short explanation of the comparison or method. Five recent works are marked as preprints. The cited exceptional-set bounds address a different quantity from the sum of squared errors in Theorem 1.1.

## Reproducing the checks

From the repository root, choose a check. The Python tests use the standard library. Rebuilding the PDF also requires pdfLaTeX.

| Command | What it checks |
| --- | --- |
| `python3 verify.py` | Bibliography, pinned source hashes and [finite integer and rational tests](verification/finite.log) |
| `python3 verify.py --stress` | The above plus [12 stress tests](verification/stress/README.md) |
| `python3 verify.py --paper` | The default checks and a fresh PDF build in `build/` |
| `python3 research/catalog.py check` | Archive checksums and cross-references, without executing historical code |
| `git ls-files` | The tracked paths, in the order used by [FILES.txt](FILES.txt) |

For kernel verification, [build the pinned Lean project](lean/README.md) and then [export and replay the proof terms](verification/REPLAY.md). The repository includes the [export digest and logs](verification/lean/grh.log). The [replay script](verification/replay.py) regenerates `proofs.ndjson`, which is not checked in. See [verification scope](verification/README.md).

## Redistribution

The original material is released under [CC BY 4.0](LICENSE). The Goldbach project dependency and the portions adapted from it retain their [Apache 2.0 terms](lean/Conjectures/LICENSE). The public TeX source archive includes the finite tests as ancillary files. The Lean sources and their check logs are distributed here.
