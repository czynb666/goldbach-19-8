# Lean 4 verification

**The 19/8 bound is not proved in Lean from GRH.** See the [exact hypotheses and open steps](STATUS.md).

Use Lean 4.36.0 and Mathlib at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, as pinned by the toolchain and manifest. Run the following from this directory with elan installed.

```sh
lake exe cache get
lake build Goldbach19
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 Goldbach19.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 checks/AuditCurrent.lean
```

The last two commands show the types of cross-module checks and inspect the axioms of selected declarations. The import graph is rooted at [Goldbach19.lean](Goldbach19.lean).

| File | What the file checks | Input still required |
|---|---|---|
| [GoldbachTransfer](Goldbach19/GoldbachTransfer.lean) | Absolute convergence for positive integers and a uniform positive lower bound for positive even integers, then a dyadic-to-global exceptional-count estimate | The dyadic mean-square inequality for the actual Mangoldt convolution |
| [FourierTransfer](Goldbach19/FourierTransfer.lean) | Exact flat-weight coefficients, Bessel transfer and the exceptional-count implication | Four estimates for the actual discrepancy, mixed term, model extension and coefficient error |
| [EndpointPowers](Goldbach19/EndpointPowers.lean) | Rational constants and inequalities for the limiting exponents, including the contradiction to a strict excess | The hypotheses on the parameters and the inequalities from the analytic and combinatorial estimates |
| [PathArithmetic](Goldbach19/PathArithmetic.lean) | Integer arithmetic of prime-labelled paths, primitive products, exact middle numerators and edge residues | The incidence graph and rational approximations |
| [GraphBounds](Goldbach19/GraphBounds.lean) | Counting pairs of paths through middle vertices of possibly differing degrees | The row graph, selected paths, exclusions and path counts at given endpoints |

The theorem `CombinedAudit.paper_transfer` uses the explicit sum over positive indices, a real singular series and the exponent $19/8+\varepsilon$. The conclusion concerns the genuine prime-pair exceptional set. The implication has a mathematical hypothesis even when the Lean axiom report lists only standard logical axioms.

The files in [checks](checks) contain extra inspection commands and the source of the integration checks. The original four modules and the later Fourier transfer were checked separately and together. Project-specific scripts or a private service are unnecessary for the build above.

## Source of the external dependency

[GrhGoldbachExceptionDensity.lean](Conjectures/Goldbach/GrhGoldbachExceptionDensity.lean) is an unmodified copy from [goldbach-proofs, revision af7ca74c](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/af7ca74cd72348f7786722e0e3f59ae2cc05890b/lean/Conjectures/Goldbach/GrhGoldbachExceptionDensity.lean). Its SHA-256 is `cdd98688f629374c4635eb35f2ff636c49e0569a23d755d9e511e1027d73a1f4`. It imports Mathlib and supplies the convolution, exceptional set and auxiliary results on exceptional integers. The [Apache 2.0 license](Conjectures/LICENSE) of the upstream project applies to that file. The five proof modules and the integration file were written for this paper.
