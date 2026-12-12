# Lean 4 verification

**Lean proves both bounds from primitive Dirichlet GRH.** The main theorem is
[`CombinedAudit.paper_bounds_of_grh`](Goldbach19.lean#L341). For every $\varepsilon>0$ it gives:

- For every real $x\ge 2$, the sum over all integers $x<n\le 2x$ of
  $|\sum_{1\le k<n}\Lambda(k)\Lambda(n-k)-n\mathfrak S(n)|^2$ is $O_\varepsilon(x^{19/8+\varepsilon})$.
- For every integer $X\ge 1$, the number of even integers $4\le n\le X$ that are not sums of two primes is $O_\varepsilon(X^{3/8+\varepsilon})$.

[`Goldbach19.DirichletGRH`](Goldbach19/DampedArc.lean#L17) says that for every primitive Dirichlet character of positive modulus, including conductor one, every zero of its L-function in the open critical strip has real part $1/2$. This is a hypothesis, not a result of the formalization. No cutoff, moment estimate or counting bound is required from the caller. See [the proof guide](STATUS.md).

[`CombinedAudit.deviations_of_grh`](Goldbach19.lean#L352) also bounds the number of terms in the same interval whose absolute error exceeds $H>0$ by $O_\varepsilon(x^{19/8+\varepsilon}/H^2)$, without a parity restriction.

## Reproduce the checks

Use Lean 4.36.0 and Mathlib at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, as pinned by the toolchain and manifest. Run the following from this directory with elan installed.

```sh
lake exe cache get
lake build Goldbach19
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 Goldbach19.lean
STATEMENT_MODE=grh lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 checks/ChainAuditStatement.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 checks/ExplicitEndpoint.lean
CHAIN_AUDIT_ROOT=CombinedAudit.paper_bounds_of_grh lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 checks/ChainAudit.lean
```

Require exit status zero for each command. Keep both selectors explicit: the five-factor implication has a different type but the same logical axioms.

1. [ChainAuditStatement](checks/ChainAuditStatement.lean) checks definitional equality of the entire compiled theorem type against `DirichletGRH → ∀ {ε : ℝ}, 0 < ε → Bounds ε` (writing `Bounds` for the two conclusions). Look for `STATEMENT OK mode=grh target=CombinedAudit.paper_bounds_of_grh`.
2. [ExplicitEndpoint](checks/ExplicitEndpoint.lean) proves `endpoint_iff` and applies the theorem in `paper_bounds` with the strip hypothesis, positive-modulus Ramanujan series and ordinary two-prime predicate written out. It identifies the classical Euler product, extends the exception bound to real $X$ by taking floors and checks both exponents. Its `five_control` confirms that the older `paper_bounds_of_grh_and_five` still expects a counting argument.
3. [ChainAudit](checks/ChainAudit.lean) traverses all dependencies for axioms and kernel-checks the reachable `Goldbach19` and `Conjectures` declarations in the loaded environment. Look for `CHAIN_OK` with root `CombinedAudit.paper_bounds_of_grh`. The recorded walk reached 76,780 declarations, including 2,305 in these two module families. Of these, 1,871 are theorem targets. The only axioms were `propext`, `Classical.choice` and `Quot.sound`.

For a separate check of exported proof terms, see the [replay instructions](../verification/REPLAY.md) and [GRH replay results](../verification/lean/grh.log). All four checker runs accepted the same export. The two negative controls rejected an altered proof of the main theorem. These results concern the dependencies of this root, not every declaration in the library or the auxiliary inspection files.

## How the proof fits together

[`fixed_cutoff`](Goldbach19.lean#L325) constructs $\psi(x)=\operatorname{smoothTransition}(2-2x)$. [FiveTheorem](Goldbach19/FiveTheorem.lean) proves `Goldbach19.Boxes.five_count` for any nonincreasing cutoff satisfying `ExtendedModel.Cutoff` and any positive loss, without GRH. The main theorem supplies this proof at loss $\varepsilon/2$ to [`paper_bounds_of_grh_and_five`](Goldbach19.lean#L296).

The count passes from `FiveCount` through `NarrowCount`, `FlatCount`, `ProductCount` and `CriticalCount` to `GridCount`. The grid estimate gives `HighFourth`; GRH enters in the folded estimates for the grid reduction and in the short-arc estimate. The two moment bounds then give the mean square and the exceptional count. The table lists local inputs to these steps and related lemmas, not additional assumptions of the main theorem.

| File | Result | Local inputs or scope |
|---|---|---|
| [GoldbachTransfer](Goldbach19/GoldbachTransfer.lean) | Absolute convergence for positive integers and a uniform positive lower bound for positive even integers, then a dyadic-to-global exceptional-count estimate | The dyadic mean-square inequality for the actual Mangoldt convolution |
| [FourierTransfer](Goldbach19/FourierTransfer.lean) | Exact flat-weight coefficients, Bessel transfer and the exceptional-count implication | Four estimates for the actual discrepancy, mixed term, model extension and coefficient error |
| [FourierScope](Goldbach19/FourierScope.lean) | Equivalence of the unrestricted four-bound assumption and the original eventual mean square | The converse allows an arbitrary model |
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
| [WeightedPair](Goldbach19/WeightedPair.lean), [QuarterAtom](Goldbach19/QuarterAtom.lean) and [NarrowCount](Goldbach19/NarrowCount.lean) | The signed pairing eliminates every zeta or log factor at or above the quarter power | `flat_iff_narrow` reduces the count to orders 4 through 40 |
| [FlatCount](Goldbach19/FlatCount.lean) | ProductCount is equivalent to a count restricted to orders 3 through 40 and the proved width bounds | `products_iff_flat` |
| [ProductCount](Goldbach19/ProductCount.lean) | CriticalCount is equivalent to a count on long products | `critical_of_products` uses the selected product on the same block |
| [CriticalCount](Goldbach19/CriticalCount.lean) | Every sufficiently large block exceeding the target satisfies the critical restrictions | `grid_of_critical` uses GRH and the critical count |
| [GroupTest](Goldbach19/GroupTest.lean), [WidthGap](Goldbach19/WidthGap.lean) and [FiveBlock](Goldbach19/FiveBlock.lean) | A narrow block exceeding the bound must have exactly five large zeta or log factors | Tests on subsets of factors |
| [FiveCount](Goldbach19/FiveCount.lean) | `narrow_iff_five` reduces the narrow count to the five-factor estimate | Monotone cutoff and positive loss |
| [FivePrefix](Goldbach19/FivePrefix.lean) and [ExcessTable](Goldbach19/ExcessTable.lean) | An excess forces a dense table on a band of primes | The two shortest large factors determine a prefix threshold |
| [TrimJoinRetained](Goldbach19/TrimJoinRetained.lean), [LiftGraph](Goldbach19/LiftGraph.lean) and [ActualRetained](Goldbach19/ActualRetained.lean) | Prune the table, select a graph and derive a row inequality | The same observations throughout |
| [RowPower](Goldbach19/RowPower.lean), [RowContradiction](Goldbach19/RowContradiction.lean) and [FiveTheorem](Goldbach19/FiveTheorem.lean) | The row bound rules out the dense table, proving `five_count` | Monotone cutoff and positive loss, no GRH |
| [HeathBrown](Goldbach19/HeathBrown.lean#L151) | Exact order-40 truncated Möbius convolution for the actual von Mangoldt function | $Y\ge16$ and $n\le Y$ |
| [RowFamily](Goldbach19/RowFamily.lean) | Aggregation over denominators and the row exponent in the limit | Rows, five power estimates and the remaining endpoint conditions |
| [EndpointPowers](Goldbach19/EndpointPowers.lean) | Rational constants and inequalities for the limiting exponents, including the contradiction to a strict excess | The hypotheses on the parameters and the inequalities from the analytic and combinatorial estimates |
| [PathArithmetic](Goldbach19/PathArithmetic.lean) | Integer arithmetic of prime-labelled paths, primitive products, exact middle numerators and edge residues | The incidence graph and rational approximations |
| [GraphBounds](Goldbach19/GraphBounds.lean) | Counting pairs of paths through middle vertices of possibly differing degrees | The row graph, selected paths, exclusions and path counts at given endpoints |

## Earlier interfaces

In v1.0.0, [`paper_transfer`](Goldbach19.lean#L97) took the mean square as an input. The [two-moment](Goldbach19.lean#L135), [high-value](Goldbach19.lean#L163), [grid](Goldbach19.lean#L177) and [narrow-product](Goldbach19.lean#L270) implications isolate successive steps. The separate [concrete cutoff check](checks/Concrete.lean) spells out the polynomials and assumes a critical count. Omitting that argument tests this particular interface, not the hypotheses of `paper_bounds_of_grh`.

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
