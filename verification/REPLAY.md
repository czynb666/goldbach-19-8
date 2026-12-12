# Rechecking the exported proofs

**All 338 requested theorems were present as theorem records and passed the four runs.** They include conditional implications. The [integral route](lean/scope.log#L351-L363) assumes GRH and a high-value fourth moment in addition to the cutoff conditions. The [finite alternative](lean/scope.log#L433-L447) uses a uniform count on translated grids. The [last implication](lean/narrow.log#L47-L59) still assumes a count on critical blocks carrying a long product with restricted factor lengths. See the [proof dependencies](lean/dependencies.log#L2079-L2340). Replaying a proof preserves every mathematical premise.

## Reproduce the checks

After [building the pinned Lean project](../lean/README.md), run these commands from the `lean/` directory with Python 3 and the checker executables from the Lean 4.36.0 toolchain on the Lake environment's path.

```sh
lake env python3 ../verification/replay.py all
lake env python3 ../verification/replay.py negative
```

The [script](replay.py) exports the targets in [AuditCurrent.lean](../lean/checks/AuditCurrent.lean) from the compiled `Goldbach19` module, with their transitive dependencies. It cross-checks names against explicit top-level `theorem` and `lemma` lines in the project's integration file and proof modules. This source check follows the current layout. It excludes private helpers, automatically generated names, auxiliary checks and the upstream dependency as independent targets. The export includes whatever the selected proofs use.

Allow at least 2 GB of spare disk for the export and temporary copies. The files stay under `lean/.lake/replay/`. To repeat one stage, replace `all` with `export`, `inventory`, `leanchecker`, `leanchecker-paranoid`, `nanoda` or `lean4lean`. Regenerate the export after a source change.

## Results

The [positive run](lean/replay.log) records the export size, SHA-256, executable hashes and exit codes. Only `propext`, `Classical.choice` and `Quot.sound` occur as axioms in the export. Nanoda was configured to reject any other axiom.

| Program | Result on the same file |
|---|---|
| `leanchecker` | Accepted, exit 0 |
| `leanchecker-paranoid` | Accepted, exit 0 |
| `nanoda_bin` | 76,180 declarations checked, exit 0 |
| `lean4lean` | 73,554 declarations checked, exit 0 |

The two Lean checker builds use the Lean kernel. The four runs include two other implementations, Lean4Lean and Nanoda. Their totals use different counting conventions. The inventory found 73,557 declaration records, including four quotient records and 1,255 inductive blocks. Counting the quotient package once gives 73,554. Expanding the 1,255 blocks into 1,255 types, 1,366 constructors and 1,257 recursors gives 76,180 when retaining the four quotient records. The project target count is 338.

## Negative control

In a disposable copy only, the script replaces the proof value of `CombinedAudit.paper_bounds_of_grh_and_narrow` with the index of its proposition. It requires exit 1 and a kernel declaration type mismatch naming that theorem. [Both checks](lean/negative.log) rejected the altered proof. Lean4Lean also emitted a PANIC diagnostic while formatting the intentional failure. Its output still reported the designated type mismatch. The log retains the relevant diagnostic lines and omits the backtrace. The original export and source files were unchanged.

## Removing the narrow count

The [test case](../lean/checks/NoNarrow.lean.in) applies the last implication with every input except the counting estimate. From the built Lean directory, run the following commands.

~~~sh
cp checks/NoNarrow.lean.in .lake/NoNarrow.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 .lake/NoNarrow.lean
~~~

The expected result is a nonzero exit with the [single open goal](lean/missing-count.log) for NarrowCount. This test identifies an input to this proof. It does not establish that the hypothesis is logically necessary.

## Removing the count

This is a source-level test of [an auxiliary check](../lean/checks/Concrete.lean). Build the main module first and run the following from the lean directory. The first invocation should succeed. The second should stop at the missing argument to the translation lemma. The temporary copy omits the count from the hypotheses, leaves a placeholder where the proof uses it, and drops the inspection commands after the theorem.

~~~sh
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 checks/Concrete.lean
workdir=$(mktemp -d)
sed -e 's/ (hcount : count (ε\/2)) :/ :/' \
    -e 's/hε (translate hcount)/hε (translate ?_)/' \
    -e '/^#print ψ/,$d' checks/Concrete.lean > "$workdir/ConcreteWithoutCount.lean"
echo 'end Concrete' >> "$workdir/ConcreteWithoutCount.lean"
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 "$workdir/ConcreteWithoutCount.lean"
~~~

Compare the [accepted theorem](lean/concrete.log#L54-L76) with the [expected error](lean/without-count.log). The recorded run used a temporary file under .lake. The unsolved goal is the same finite count at half the requested loss. This tests the premises of the displayed derivation, with no claim about other possible proofs.

## Scope

The [dependency inspection](../lean/checks/Dependencies.lean) follows references in the types and bodies of the project's compiled declarations, traversing helpers and showing which of the 338 named theorems are reached. It stops at external modules. This explains, for example, why the graph results and distance bounds can each be valid while their analytic application remains open. The [frequency-five example](../lean/checks/CheckAtFive.lean) gives a separate, concrete test of which coefficient the model theorem controls.
