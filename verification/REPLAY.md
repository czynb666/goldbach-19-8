# Rechecking the exported proofs

**Four checker runs accepted the export for `CombinedAudit.paper_bounds_of_grh`.** The [root theorem](../lean/Goldbach19.lean#L341) assumes Dirichlet GRH for primitive characters and a positive loss. It supplies the cutoff and the five-factor count in its proof. The [record](lean/grh.log) covers this theorem's dependencies, not every theorem in the repository. Replay retains all mathematical hypotheses.

## Reproduce the checks

After [building the pinned Lean project](../lean/README.md), run these commands from the `lean/` directory with Python 3 and the checker executables from the Lean 4.36.0 toolchain on the Lake environment's path.

```sh
lake env python3 ../verification/replay.py all
lake env python3 ../verification/replay.py negative
```

The [script](replay.py) sets `STATEMENT_MODE=grh` for [the statement check](../lean/checks/ChainAuditStatement.lean) and `CHAIN_AUDIT_ROOT=CombinedAudit.paper_bounds_of_grh` for [the dependency walk](../lean/checks/ChainAudit.lean). It requires a matching statement, a single `CHAIN_OK` for this exact root and the three logical axioms below. It compares the second field of every `CHAIN_THM` line, in order, against [the 1,871 arguments](lean/grh-targets.txt). Each line is passed unchanged as one argument after `leanexport Goldbach19 --`. Do not sort the list or remove generated or private names.

The walk finds 2,305 reachable declarations in `Goldbach19` and `Conjectures`, including 434 non-theorems. The 1,871 theorem targets include 456 private and 334 upstream targets; these categories overlap. The inventory checks all 2,305 names and kinds against the export, preserving numeric components of private names. The [explicit formulation](../lean/checks/ExplicitEndpoint.lean) is checked separately in Lean, not among these targets.

Allow at least 2 GB of spare disk for the export and temporary copies under `lean/.lake/replay/`. `all` creates a fresh export, inventories it and runs the four checkers. `negative` uses that export. For individual stages replace `all` with `export`, `inventory`, `leanchecker`, `leanchecker-paranoid`, `nanoda` or `lean4lean`. Rebuild and rerun `all` after any source, dependency or toolchain change. Matching names alone do not establish that an old export is current.

## Results

The [recorded export](lean/grh.log) was 643,957,540 bytes, SHA-256 `02f277b0c1f26df382bed6d2290d27b5e9aa27b57698221e97594bf8ee42c0b9`. Only `propext`, `Classical.choice` and `Quot.sound` occur as axioms. Nanoda was configured to reject any other axiom. The portable script reports fresh hashes; the recorded values describe the original run.

| Program | Result on the same file |
|---|---|
| `leanchecker` | Accepted, exit 0 |
| `leanchecker-paranoid` | Accepted, exit 0 |
| `nanoda_bin` | 77,806 declarations checked, exit 0 |
| `lean4lean` | 75,140 declarations checked, exit 0 |

The two Lean checker builds use the same kernel. Lean4Lean and Nanoda are two other implementations. Of 75,143 declaration records, grouping the four quotient records as one gives 75,140. Expanding 1,275 inductive blocks into 1,275 types, 1,386 constructors and 1,277 recursors while retaining the four quotient records gives 77,806. This exceeds the 76,780 declarations reached by the walk across all libraries because the export packages 1,026 additional recursors.

## Negative control

In a disposable copy the script replaces only the `value` index of `CombinedAudit.paper_bounds_of_grh` with its `type` index. [Both `leanchecker-paranoid` and `lean4lean`](lean/grh.log) exited 1 with a kernel declaration type mismatch naming that exact theorem. An error for `CombinedAudit.paper_bounds_of_grh_and_five` would not qualify. Lean4Lean also emitted a PANIC diagnostic while printing the error. A PANIC alone does not count as a rejection.

## Earlier replay

The [earlier positive run](lean/replay.log) used 338 explicit project theorems and lemmas from [AuditCurrent.lean](../lean/checks/AuditCurrent.lean), checked against source lines. The list excluded private, generated and upstream declarations as independent targets. All four runs accepted that export (73,557 records, 76,180 expanded, 73,554 with the quotient package grouped). The [earlier negative control](lean/negative.log) altered `CombinedAudit.paper_bounds_of_grh_and_narrow`. These logs do not certify the current root.

The [integral route](lean/scope.log#L351-L363), [finite alternative](lean/scope.log#L433-L447) and [narrow implication](lean/narrow.log#L47-L59) have different additional hypotheses. The following omission tests concern those specific derivations, not the hypotheses of the new root.

## Removing the narrow count

The [test case](../lean/checks/NoNarrow.lean.in) applies the narrow implication with every input except the counting estimate. From the built Lean directory, run the following commands.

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

The earlier [dependency inspection](../lean/checks/Dependencies.lean) follows references in types and bodies, traverses helpers and [reports which of the 338 named theorems are reached](lean/dependencies.log#L2079-L2340). It stops at external modules. The [frequency-five example](../lean/checks/CheckAtFive.lean) gives a separate test of which coefficient the model theorem controls.
