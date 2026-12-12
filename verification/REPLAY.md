# Rechecking the exported proofs

**All 166 requested theorems were present as theorem records and passed the four runs.** They include conditional implications. For the main implication, read [the GRH and high-value assumptions](lean/scope.log#L351-L362) alongside [the proof dependencies](lean/dependencies.log#L303). Replaying a proof preserves every mathematical premise.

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
| `nanoda_bin` | 74,951 declarations checked, exit 0 |
| `lean4lean` | 72,335 declarations checked, exit 0 |

The two Lean checker builds use the Lean kernel. The four runs include two other implementations, Lean4Lean and Nanoda. Their totals use different counting conventions. The inventory found 72,338 declaration records, including four quotient records and 1,250 inductive blocks. Counting the quotient package once gives 72,335. Expanding the 1,250 blocks into 1,250 types, 1,361 constructors and 1,252 recursors gives 74,951 when retaining the four quotient records. The project target count remains 166.

## Negative control

In a disposable copy only, the script replaces the proof value of `Goldbach19.ExtendedModel.exceptionalCount_of_three_moments` with the index of its proposition. It requires exit 1 and a kernel declaration type mismatch naming that theorem. [Both checks](lean/negative.log) rejected the altered proof. Lean4Lean also emitted a PANIC diagnostic while formatting the intentional failure. Its output still reported the designated type mismatch. The log retains the relevant diagnostic lines and omits the backtrace. The original export and source files were unchanged.

## Scope

The [dependency inspection](../lean/checks/Dependencies.lean) follows references in the types and bodies of the project's compiled declarations, traversing helpers and showing which of the 166 named theorems are reached. It stops at external modules. This explains, for example, why the graph results and distance bounds can each be valid while their analytic application remains open. The [frequency-five example](../lean/checks/CheckAtFive.lean) gives a separate, concrete test of which coefficient the model theorem controls.
