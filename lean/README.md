# Lean 4 verification

**The 19/8 bound is not proved in Lean from GRH.** See the [exact hypotheses and open steps](STATUS.md).

Use Lean 4.36.0 and Mathlib at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, as pinned by the toolchain and manifest. Run the following from this directory with elan installed.

```sh
lake exe cache get
lake build Goldbach19
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 Goldbach19.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 checks/AuditCurrent.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 checks/Scope.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 checks/Dependencies.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 checks/Concrete.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 checks/CheckAtFive.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 checks/Multipliers.lean
```

The inspection files report the axioms of selected declarations and show [the precise hypotheses](../verification/lean/scope.log). The import graph is rooted at [Goldbach19.lean](Goldbach19.lean).

| File | What the file checks | Input still required |
|---|---|---|
| [GoldbachTransfer](Goldbach19/GoldbachTransfer.lean) | Absolute convergence for positive integers and a uniform positive lower bound for positive even integers, then a dyadic-to-global exceptional-count estimate | The dyadic mean-square inequality for the actual Mangoldt convolution |
| [FourierTransfer](Goldbach19/FourierTransfer.lean) | Exact flat-weight coefficients, Bessel transfer and the exceptional-count implication | Four estimates for the actual discrepancy, mixed term, model extension and coefficient error |
| [FourierScope](Goldbach19/FourierScope.lean) | Equivalence of the unrestricted four-bound assumption and the original eventual mean square | Neither side is established |
| [ExtendedModel](Goldbach19/ExtendedModel.lean) | Integrability and exact coefficients of the global sum of translated squares | Flat, absolutely summable model weights |
| [RankinTail](Goldbach19/RankinTail.lean) | Uniform absolute bound for the truncation and a denominator tail with exponent 3/4 | Positive indices and cutoff |
| [ModelError](Goldbach19/ModelError.lean) | Squared coefficient error at a square-root cutoff | Input supplied by RankinTail |
| [FareyTransfer](Goldbach19/FareyTransfer.lean) | Combines the proved coefficient error with Bessel, then derives the exceptional count | A cutoff and a cell map satisfying the three moment estimates, including integrability |
| [RealScales](Goldbach19/RealScales.lean) | Integer blocks cover the interval for every real scale, including the extra odd endpoint | An eventual estimate for a fixed nonnegative sequence |
| [FiniteCells](Goldbach19/FiniteCells.lean) | Integrability for finite measurable choices of the local model | A finite set of labels with measurable fibres |
| [ArcChoice](Goldbach19/ArcChoice.lean) | Measurable minimizer, both distance estimates and integrability for a fixed partition | Three quantitative bounds on the integrals |
| [ArcPacking](Goldbach19/ArcPacking.lean) | A uniform logarithmic sum over all omitted rational centres | The preferred label and positive order |
| [WeightDecay](Goldbach19/WeightDecay.lean) | The geometric bound for the complete weighted polynomial | Nonincreasing cutoff on the positive half-line including zero |
| [ModelExtension](Goldbach19/ModelExtension.lean) | Pointwise extension error and its squared integral at exponent $2+\eta$ | The same cutoff, no GRH |
| [TwoBounds](Goldbach19/TwoBounds.lean) | Supplies the third integral bound | The fourth and mixed moments |
| [PrimeEnergy](Goldbach19/PrimeEnergy.lean) | Pointwise kernel size and Parseval for the actual prime weights | The same cutoff |
| [ShortArcs](Goldbach19/ShortArcs.lean) | Bounds the mixed term using the fourth moment, the prime energy and local information | ShortError and the discrepancy fourth moment |
| [LocalEnergy](Goldbach19/LocalEnergy.lean) | Second moment of the chosen model by summing over all rational centres | The same cutoff |
| [HighMinor](Goldbach19/HighMinor.lean) | Reduces the remaining fourth moment to large values of the prime sum on minor arcs | ShortError and HighFourth |
| [DampedArc](Goldbach19/DampedArc.lean) | Retains the phase scale in the exponential-weight additive estimate | Dirichlet GRH for primitive characters |
| [DampedKernel](Goldbach19/DampedKernel.lean) and [DampedShift](Goldbach19/DampedShift.lean) | Compare the pole with a positive-frequency geometric series and bound the translated discrepancy for every shift | The shifted estimate uses primitive Dirichlet GRH |
| [DampedEnergy](Goldbach19/DampedEnergy.lean), [DampedPrefix](Goldbach19/DampedPrefix.lean) and [DampedAbel](Goldbach19/DampedAbel.lean) | Bound the weighted integral, recover partial sums, apply summation by parts to the cutoff | The translated bound, absolute summability and a Lipschitz cutoff |
| [DampedShort](Goldbach19/DampedShort.lean) | Identifies the coefficients and proves ShortError for the actual selected cells | Primitive Dirichlet GRH, Cutoff and Lipschitz continuity on $[0,1]$ |
| [AllModels](Goldbach19/AllModels.lean) | At sufficiently large scales every point in the high minor set dominates the main terms at all reduced fractions of order up to $4X$ | Nonincreasing cutoff |
| [Levels](Goldbach19/Levels.lean) | Converts counts at comparable heights and denominators into a fourth moment | A uniform bound on each block |
| [GridCount](Goldbach19/GridCount.lean) | Integrates finite sums over translations and handles lower heights by Parseval | GridCount and nonincreasing cutoff |
| [GridGeometry](Goldbach19/GridGeometry.lean) | Proves circular separation and simultaneous discrepancy comparisons | Membership in a block |
| [ReducePhase](Goldbach19/ReducePhase.lean) and [ExponentialGrid](Goldbach19/ExponentialGrid.lean) | Reduce any grid fraction without changing the principal coefficient and replace the pole by a periodic main term | The additive mean square uses primitive Dirichlet GRH |
| [Cumulative](Goldbach19/Cumulative.lean) and [WeightedGrid](Goldbach19/WeightedGrid.lean) | Convert symmetric bounds to a weighted integral on the circle | Continuous integrand and a bound at each radius |
| [KernelPacking](Goldbach19/KernelPacking.lean), [GridAbel](Goldbach19/GridAbel.lean) and [SampleGrid](Goldbach19/SampleGrid.lean) | Transfer the grid estimate to separated samples with the actual cutoff | Primitive Dirichlet GRH, Lipschitz cutoff and separation |
| [FoldedGrid](Goldbach19/FoldedGrid.lean) and [Denominators](Goldbach19/Denominators.lean) | Simultaneous folded counts and a bound for each selected denominator | Primitive Dirichlet GRH, a block and a regular cutoff |
| [FactorSupport](Goldbach19/FactorSupport.lean) and [FactorTuples](Goldbach19/FactorTuples.lean) | Nonzero Dirichlet products and their expansion over labelled tuples | None |
| [DyadicBoxes](Goldbach19/DyadicBoxes.lean) and [PieceSupport](Goldbach19/PieceSupport.lean) | Dyadic expansion with length and restricted Möbius widths | Scale at least 16 for the expansion |
| [SignedBoxes](Goldbach19/SignedBoxes.lean) and [SelectPiece](Goldbach19/SelectPiece.lean) | A large product paired on the same samples and phases | Nonempty block at scale X at least 4 |
| [GridParseval](Goldbach19/GridParseval.lean) and [GridMass](Goldbach19/GridMass.lean) | Exact discrete Parseval on the translated grid and two energy estimates | Cutoff hypotheses for the prime estimate |
| [PieceCoefficients](Goldbach19/PieceCoefficients.lean) and [ProductLength](Goldbach19/ProductLength.lean) | Uniform coefficient and energy bounds at any positive power loss | Cutoff and block hypotheses for the energy estimate |
| [Multipliers](Goldbach19/Multipliers.lean) and [CapSum](Goldbach19/CapSum.lean) | Determinant spacing and geometric sums on the original circle | The single-point estimate uses the folded bound |
| [FlatAbel](Goldbach19/FlatAbel.lean), [FlatAtom](Goldbach19/FlatAtom.lean) and [Rectangle](Goldbach19/Rectangle.lean) | Sum first over the selected zeta or log variable | The original cutoff remains on the full product |
| [FlatProduct](Goldbach19/FlatProduct.lean) and [FlatLength](Goldbach19/FlatLength.lean) | For each such factor of width $W$, $WV\le LX^\eta$ for every positive loss and $X$ large enough | The threshold is uniform over the products |
| [JointSieve](Goldbach19/JointSieve.lean), [OrbitPairs](Goldbach19/OrbitPairs.lean) and [ReturnSum](Goldbach19/ReturnSum.lean) | Amplified collisions and simultaneous returns on the original observations | Explicit size and height conditions |
| [WeightedPair](Goldbach19/WeightedPair.lean), [QuarterAtom](Goldbach19/QuarterAtom.lean) and [NarrowCount](Goldbach19/NarrowCount.lean) | The signed pairing with a monotone cutoff eliminates every zeta or log factor at or above the quarter power | [NarrowCount](STATUS.md#narrow-products) remains open for orders 4 through 40 |
| [FlatCount](Goldbach19/FlatCount.lean) | ProductCount is equivalent to a count restricted to orders 3 through 40 and the proved width bounds | FlatCount remains open |
| [ProductCount](Goldbach19/ProductCount.lean) | CriticalCount is equivalent to a count on long products | The count itself is open |
| [CriticalCount](Goldbach19/CriticalCount.lean) | Every sufficiently large block exceeding the target satisfies the critical restrictions | CriticalCount is an extra hypothesis only for the deduction of GridCount |
| [HeathBrown](Goldbach19/HeathBrown.lean) | Exact order-40 truncated Möbius convolution for the actual von Mangoldt function | The subsequent grouping and bilinear estimates |
| [RowFamily](Goldbach19/RowFamily.lean) | Aggregation over denominators and the row exponent in the limit | Rows, five power estimates and the remaining endpoint conditions |
| [EndpointPowers](Goldbach19/EndpointPowers.lean) | Rational constants and inequalities for the limiting exponents, including the contradiction to a strict excess | The hypotheses on the parameters and the inequalities from the analytic and combinatorial estimates |
| [PathArithmetic](Goldbach19/PathArithmetic.lean) | Integer arithmetic of prime-labelled paths, primitive products, exact middle numerators and edge residues | The incidence graph and rational approximations |
| [GraphBounds](Goldbach19/GraphBounds.lean) | Counting pairs of paths through middle vertices of possibly differing degrees | The row graph, selected paths, exclusions and path counts at given endpoints |

For the [two-moment theorem](Goldbach19.lean#L132), read [the exact inputs](../verification/lean/scope.log#L186). The [alternative theorem](Goldbach19.lean#L145) uses [a local bound and a minor-arc fourth moment](../verification/lean/scope.log#L228). The [GRH implication](Goldbach19.lean#L160) proves the local bound and still uses [HighFourth](../verification/lean/scope.log#L351-L362). A [further implication](Goldbach19.lean#L174) replaces that input by [a uniform count on finite samples](../verification/lean/scope.log#L385-L404). The [critical-block implication](Goldbach19.lean#L188) requires this estimate only on [critical blocks](STATUS.md#critical-blocks). The [product implication](Goldbach19.lean#L203) uses [ProductCount](STATUS.md#long-products). It also gives [a two-sided deviation estimate](Goldbach19.lean#L218). The [narrow-product implication](Goldbach19.lean#L268) has an [explicit remaining count](../verification/lean/narrow.log#L47-L59). The [inspection file](checks/NarrowAudit.lean) prints its inputs. See [replaying proof terms](../verification/REPLAY.md) for the separate checker runs.

The theorem `CombinedAudit.paper_transfer` uses the explicit sum over positive indices, a real singular series and the exponent $19/8+\varepsilon$. The conclusion concerns the genuine prime-pair exceptional set. The implication has a mathematical hypothesis even when the Lean axiom report lists only standard logical axioms.

The files in [checks](checks) contain extra inspection commands and the source of the integration checks. The current inspection imports all the listed modules together. Project-specific scripts or a private service are unnecessary for the build above.

## Check with a concrete cutoff

[Concrete.lean](checks/Concrete.lean) is a separate inspection file. It verifies a fixed smooth nonincreasing function, identifies the finite polynomials and checks the singular series and the exceptional set against explicit formulas. [The result](../verification/lean/concrete.log#L54-L66) still needs a count. See [the deliberate omission test](../verification/REPLAY.md#removing-the-count) for the precise missing argument. These ten auxiliary theorems are checked by Lean separately from the 338 replay targets.

## Counting multiples of a single point

[Multipliers.lean](Goldbach19/Multipliers.lean) gives a finite determinant proof for §3. Its [nine public results](../verification/lean/multipliers.log) are included among the 338 replay targets. The [new implication](Goldbach19.lean#L241) uses this proof to restrict each zeta and log factor. See [what remains](STATUS.md#individual-factor-lengths).

## Source of the external dependency

[GrhGoldbachExceptionDensity.lean](Conjectures/Goldbach/GrhGoldbachExceptionDensity.lean) is an unmodified copy from [goldbach-proofs, revision 6241919f](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/6241919f42bb85abcb75fcff7162e8ef462778fc/lean/Conjectures/Goldbach/GrhGoldbachExceptionDensity.lean). Its SHA-256 is `cdd98688f629374c4635eb35f2ff636c49e0569a23d755d9e511e1027d73a1f4`. It imports Mathlib and supplies the convolution, exceptional set and auxiliary results on exceptional integers. The [Apache 2.0 license](Conjectures/LICENSE) of the upstream project applies to that file. The proof modules and the integration file were prepared for this paper. [RankinTail](Goldbach19/RankinTail.lean), [DampedArc](Goldbach19/DampedArc.lean) and [DampedPrefix](Goldbach19/DampedPrefix.lean) each adapt parts of the Apache-licensed dependency, as indicated in their sources. The new proofs use its results on primitive smoothed twists and the passage to additive phases.

Six more unmodified files from [goldbach-proofs at 6241919f](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/6241919f42bb85abcb75fcff7162e8ef462778fc/lean/Conjectures/Goldbach/KcDeviationGridMeanSquare) supply the additive estimate for the exponential weight. The original dependency and Apache 2.0 license are byte-identical at this revision. These six files retain that license. An eighth file, [MinorDivisorBounds](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/6241919f42bb85abcb75fcff7162e8ef462778fc/lean/Conjectures/Goldbach/LinnikK3GrhOutsideL2Mass/MinorDivisorBounds.lean), supplies the divisor bound used on the coefficients. The original credit to Crescent12138 and ArithmeticDivisorConstantsKit and the Apache 2.0 license are retained. The [source check](../verify.py) verifies the file list and all eight SHA-256 digests.

| Imported file | SHA-256 |
|---|---|
| [ExplicitFormulaL2.lean](Conjectures/Goldbach/KcDeviationGridMeanSquare/ExplicitFormulaL2.lean) | `fae32d217a7bb511b26bc2bc8d013ad467ad0109f6ec6304a0a09d85b29a22f7` |
| [ExplicitFormulaL2B.lean](Conjectures/Goldbach/KcDeviationGridMeanSquare/ExplicitFormulaL2B.lean) | `4dbd6e066ae4913d557466d984c64f972bd648581abb707955c7250dec3faa8c` |
| [Lemma5.lean](Conjectures/Goldbach/KcDeviationGridMeanSquare/Lemma5.lean) | `4edb66682581dc5bcbe5c4f77b8a3f8a0a72e3e77eb9ce23890eceabae71cd95` |
| [Lemma5Grid.lean](Conjectures/Goldbach/KcDeviationGridMeanSquare/Lemma5Grid.lean) | `c077a9fb844c45711791d72744341688ddec4b1b9bce75566716f56cd7c29f1c` |
| [OscillatoryKernel.lean](Conjectures/Goldbach/KcDeviationGridMeanSquare/OscillatoryKernel.lean) | `98b51588d72a1ad60ec538b6a64e6d0af648189d525a1d8c8c48ceb2f9ab925a` |
| [SobolevAndMoment.lean](Conjectures/Goldbach/KcDeviationGridMeanSquare/SobolevAndMoment.lean) | `e658b1e52e01d44aa2ebda7735b146792e668e0aaa55bee34b75a41ffaeab8f6` |
| [MinorDivisorBounds.lean](Conjectures/Goldbach/LinnikK3GrhOutsideL2Mass/MinorDivisorBounds.lean) | `3d10d764b54a2834008f183d469c7aa6026c2ed800b811b309503e1d6e2b8cf3` |
