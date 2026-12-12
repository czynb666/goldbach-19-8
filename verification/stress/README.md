# Additional finite tests

Run `python3 verify.py --stress` from the repository root. The command runs the six original programs, then the ten programs in this directory. The [log](../stress.log) includes both sets. The first nine checks were designed against [v1.0.0](https://github.com/czynb666/goldbach-19-8/tree/v1.0.0). A test exercises the indicated identities or finite cases. It cannot prove an asymptotic estimate or certify the analytic argument.

| Program | What to check |
|---|---|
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
