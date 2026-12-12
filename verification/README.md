# Verification record

The [Lean theorem](../lean/Goldbach19.lean#L341) `CombinedAudit.paper_bounds_of_grh` proves the mean-square bound with exponent $19/8+\varepsilon$ and the exceptional-count bound with exponent $3/8+\varepsilon$ assuming Dirichlet GRH for primitive characters and $\varepsilon>0$. The proof supplies the cutoff and the five-factor count. This is neither a proof of GRH nor a line-by-line review of the [paper](../paper/goldbach-19-8.pdf).

## Current Lean checks

* [Results](lean/grh.log) and [reproduction instructions](REPLAY.md) cover the root statement, its dependencies and the exported proofs. The [statement check](../lean/checks/ChainAuditStatement.lean) compares the complete proposition by definitional equality. A list of logical axioms alone does not identify mathematical hypotheses.
* [Explicit endpoint](../lean/checks/ExplicitEndpoint.lean) separately proves the equivalence with a positive-modulus series and an explicit set of even integers from 4 through the floor of a real upper bound with no two-prime representation. The root itself uses a natural upper bound for that count. These auxiliary proofs are checked by Lean separately from the replay.
* [Dependency walk](../lean/checks/ChainAudit.lean) selects [1,871 theorem targets](lean/grh-targets.txt) from the compiled proof, including upstream, private and generated theorems. Four runs accepted the same export. Two checkers rejected a copy with just the root proof altered. The [scope and counts](REPLAY.md#results) distinguish theorem targets from all exported dependencies.

## Finite checks

* [Finite runs](finite.log) record six deterministic Python programs. They check examples of the path arithmetic, prime-label exchange, row counts, truncation and exponent inequalities. Several bounds are verified by rational vertex enumeration. The examples do not certify the passage from a prime sum to a graph.
* [Additional finite tests](stress/README.md) exercise the same objects at the endpoints and with repeated labels, irregular degrees and nonunit residues. [Results](stress.log) include the six original tests.

## Earlier Lean records

* [Fourier transfer](lean/fourier.log) records the finite inequality and the conditional exceptional-count theorem added after v1.0.0. The [build](lean/current-build.log) and [inspection](lean/current-axioms.log) named `current` belong to the earlier 338-target snapshot. The [scope inspection](lean/scope.log) describes several conditional implications. The [narrow implication](lean/narrow.log#L47-L59) uses a count on critical blocks with restricted factor lengths. The [folded count](lean/scope.log#L552-L565) does not need that premise.
* [Single-point multiplier count](lean/multipliers.log) gives two exact statements and nine axiom reports for [the determinant proof](../lean/Goldbach19/Multipliers.lean). All nine statements were included in the earlier replay.
* [Concrete cutoff](lean/concrete.log) prints the finite sums, the counting premise and the implication with a specific smooth weight. [Removing that premise](lean/without-count.log) gives an intentional failure. The [reproduction instructions](REPLAY.md#removing-the-count) use a disposable file.
* [Earlier replay](REPLAY.md#earlier-replay) and [dependency inspection](lean/dependencies.log) concern the 338 named targets. [An explicit example](lean/at-five.log) checks the difference between the two coefficients.
* [Lean build](lean/build.log) records the v1.0.0 compilation of the original four modules and their imported Goldbach dependency, using the cached packages from the pinned manifest. Lean reports module-system migration suggestions. The last line records the successful build.
* [Integration](lean/integration.log) records Lean's inspection of the v1.0.0 imports together. The argument `hMS` is a hypothesis of `CombinedAudit.paper_transfer`, not of the current root.
* [Axioms](lean/axioms.log) collects the distinct axiom reports for individual declarations requested by the inspection commands. The only names reported are `propext`, `Classical.choice` and `Quot.sound`. Logical axioms and mathematical hypotheses are different. Read the theorem statements for the hypotheses.

Run `python3 verify.py --paper` from the repository root for the numerical checks, bibliography coverage and a three-pass TeX build. The regenerated PDF is saved under `build/`. Follow the [Lean instructions](../lean/README.md) separately to repeat the formal checks.
