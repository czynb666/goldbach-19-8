# Verification record

The [paper](../paper/goldbach-19-8.pdf) gives the analytic argument under Dirichlet GRH. These files record checks of particular steps. They do not constitute a formal verification of the main theorem or a human review.

* [Finite runs](finite.log) record six deterministic Python programs. They check examples of the path arithmetic, prime-label exchange, row counts, truncation and exponent inequalities. Several bounds are verified by rational vertex enumeration. The examples do not certify the passage from a prime sum to a graph.
* [Additional finite tests](stress/README.md) exercise the same objects at the endpoints and with repeated labels, irregular degrees and nonunit residues. [Results](stress.log) include the six original tests.
* [New Fourier transfer](lean/fourier.log) records the finite inequality and the conditional exceptional-count theorem added after v1.0.0. [Current build](lean/current-build.log) and [current inspection](lean/current-axioms.log) cover the enlarged project and 86 selected declarations. The inspection includes the reverse implication for freely chosen Fourier models. See [open steps](../lean/STATUS.md) for the analytic inputs still required.
* [Lean build](lean/build.log) records the v1.0.0 compilation of the original four modules and their imported Goldbach dependency, using the cached packages from the pinned manifest. Lean reports module-system migration suggestions. The last line records the successful build.
* [Integration](lean/integration.log) records Lean's inspection of the imports together. In particular, the argument `hMS` is a hypothesis of `CombinedAudit.paper_transfer`. A proof of that hypothesis from Dirichlet GRH is outside the scope of the Lean files.
* [Axioms](lean/axioms.log) collects the distinct axiom reports for individual declarations requested by the inspection commands. The only names reported are `propext`, `Classical.choice` and `Quot.sound`. Logical axioms and mathematical hypotheses are different. Read the theorem statements for the hypotheses.

Run `python3 verify.py --paper` from the repository root for the numerical checks, bibliography coverage and a three-pass TeX build. The regenerated PDF is saved under `build/`. Follow the [Lean instructions](../lean/README.md) separately to repeat the formal checks.
