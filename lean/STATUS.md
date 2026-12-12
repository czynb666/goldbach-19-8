# What remains to prove in Lean

**There is no Lean proof here that Dirichlet GRH implies the 19/8 mean-square estimate.** The numerical value 19/8 occurs both in an exponent calculation and in mathematical hypotheses. It is important to inspect the full types.

## Two conditional implications

1. [The original theorem](Goldbach19/GoldbachTransfer.lean#L181) takes the dyadic mean square as an explicit argument `hMS`. The [integration check](Goldbach19.lean) verifies the positive phase and the convolution over positive indices, then assumes that same mean square in `CombinedAudit.paper_transfer`. The conclusion is the prime-pair exceptional count with exponent $3/8+\varepsilon$.
2. [The Fourier transfer](Goldbach19/FourierTransfer.lean#L46) proves a finite inequality at integer scale $X$. The coefficients must agree with the von Mangoldt function through $2X$. Given an integrable comparison $G$ and a splitting of their exponential sum as $D+M$, with the indicated square-integrability, the squared error is at most

$$
5\left(\int |D|^4+2\int |MD|^2+\int |M^2-G|^2+
\sum_{X<n\le 2X}|\widehat G(n)-n\mathfrak S(n)|^2\right).
$$

The proof uses the exact convolution coefficient and Bessel's inequality on the unit circle. [HasFourierBounds](Goldbach19/FourierTransfer.lean#L108) asks for witnesses and a common upper bound $B$ for the four quantities inside the parentheses, counting the mixed integral once. Lean then gives a mean-square bound $25B$. [The final implication](Goldbach19/FourierTransfer.lean#L133) assumes these bounds at $B=AX^{19/8+\varepsilon}$ for all sufficiently large integer $X$ and derives the same exceptional count. The release v1.0.0 predates this second implication.

Neither implication constructs the required estimates from GRH. The new file proves a transfer valid for any functions satisfying its hypotheses. See the [actual Lean output](../verification/lean/fourier.log).

## Missing analytic and combinatorial steps

| Paper | What the Lean project still needs |
|---|---|
| §2 | Derive the all-residue bound including the derivative for the chosen smooth weight under Dirichlet GRH. Establish the high-value set, its separation and its bounds on every required grid. |
| §§3–4 | Prove the decomposition with common coefficients, bilinear bound, grouping, prime extraction and sample estimates on that same set. |
| §§5–6 | Produce a graph from those actual incidences. Supply the degree, lattice, rational approximation and path multiplicity bounds for that graph. Prove that the finite path count implies the limiting inequalities. |
| Proposition 6.2 | Deduce the integral fourth-moment estimate for the Farey discrepancy from the preceding argument. |
| §7 | Construct the paper's $M$ and $G$ and prove the mixed, model-extension and singular-series error estimates with uniform constants. Match the integer-scale formal statement to the full range of the paper. |

In particular, [EndpointPowers.Params.fourth_bound](Goldbach19/EndpointPowers.lean#L317) concerns a real-valued expression in the limiting exponents. Its input includes a comparison on a row. No function on the circle occurs in its conclusion. [PathArithmetic](Goldbach19/PathArithmetic.lean) and [GraphBounds](Goldbach19/GraphBounds.lean) prove integer and finite graph lemmas under their own hypotheses. They are not used to prove the existence of the functions or estimates in `HasFourierBounds`.

A related [external Lean theorem on exponential weights](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/af7ca74cd72348f7786722e0e3f59ae2cc05890b/lean/Conjectures/Goldbach/KcDeviationGridMeanSquare/Lemma5Grid.lean#L971) uses GRH and subtracts a polar term. Its weight, main term and derivative coverage differ from Lemma 2.1. The paper gives its own proof of the latter.

A successful build checks that Lean accepted the declarations with their stated assumptions. An axiom inspection reports logical dependencies and leaves hypotheses in the statement untouched.
