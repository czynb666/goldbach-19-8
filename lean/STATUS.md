# What remains to prove in Lean

**There is no Lean proof here that Dirichlet GRH implies the 19/8 mean-square estimate.** The numerical value 19/8 occurs both in an exponent calculation and in mathematical hypotheses. It is important to inspect the full types.

## The original implication and the unrestricted Fourier transfer

1. [The original theorem](Goldbach19/GoldbachTransfer.lean#L191) takes the dyadic mean square as an explicit argument `hMS`. The [integration check](Goldbach19.lean) verifies the positive phase and the convolution over positive indices, then assumes that same mean square in `CombinedAudit.paper_transfer`. The conclusion is the prime-pair exceptional count with exponent $3/8+\varepsilon$.
2. [The Fourier transfer](Goldbach19/FourierTransfer.lean#L46) proves a finite inequality at integer scale $X$. The coefficients must agree with the von Mangoldt function through $2X$. Given an integrable comparison $G$ and a splitting of their exponential sum as $D+M$, with the indicated square-integrability, the squared error is at most

$$
5\left(\int |D|^4+2\int |MD|^2+\int |M^2-G|^2+
\sum_{X<n\le 2X}|\widehat G(n)-n\mathfrak S(n)|^2\right).
$$

The proof uses the exact convolution coefficient and Bessel's inequality on the unit circle. [HasFourierBounds](Goldbach19/FourierTransfer.lean#L108) asks for witnesses and a common upper bound $B$ for the four quantities inside the parentheses, counting the mixed integral once. Lean then gives a mean-square bound $25B$. [The final implication](Goldbach19/FourierTransfer.lean#L133) assumes these bounds at $B=AX^{19/8+\varepsilon}$ for all sufficiently large integer $X$ and derives the same exceptional count. The release v1.0.0 predates this second implication.

Neither implication constructs the required estimates from GRH. The new file proves a transfer valid for any functions satisfying its hypotheses. See the [actual Lean output](../verification/lean/fourier.log).

### A converse for unrestricted models

[Lean also proves the converse up to constants](Goldbach19/FourierScope.lean). Write $E_X$ for the dyadic squared error. Take the Mangoldt coefficients through $2X$ and zero beyond. Put the entire resulting polynomial $S$ into $M$, and choose $D=0$, $G=S^2$. The three integrals then vanish and the final sum is exactly $E_X$. Thus

$$
E_X \le B \quad\Longrightarrow\quad
\texttt{HasFourierBounds}\ X\ B
\quad\Longrightarrow\quad E_X \le 25 B .
$$

With a free multiplicative constant and the same threshold quantifiers, the two assumptions are **equivalent**. See `eventual_fourier_bounds_iff`. This is why the estimates must be proved for a specified model.

### Links checked since v1.0.0

* [HeathBrown](Goldbach19/HeathBrown.lean) proves the exact truncated convolution identity for $n\le Y$ and $Y\ge16$, with $Q=\lfloor\sqrt Y\rfloor$, cutoff $Q^{1/16}$ and order 40.
* [RowFamily](Goldbach19/RowFamily.lean) applies the finite row theorem for each denominator and proves $D(\sum P_q)^2\le NL^2(\sum E_q)^2$. The cap $L$ is required on **all** separated paths of the enlarged row. With five separate power estimates and $Q$ tending to infinity, this supplies the row comparison used by `Params.no_excess`. The remaining exponent conditions still enter as hypotheses.
* [ExtendedModel](Goldbach19/ExtendedModel.lean) defines the sum of translated squares $G$ from §7. For absolutely summable weights zero at 0 and equal to 1 on $[1,2X]$, it proves integrability and $\widehat G(n)=(n-1)\mathfrak S_P(n)$ for $1\le n\le 2X$.

## Transfer for the specified global model

For this model the **coefficient error** in the fourth term above has a Lean proof. For all positive $n,P$, [rankin_tail](Goldbach19/RankinTail.lean#L170) gives a single constant $C$ such that

$$
|\mathfrak S_P(n)|\le Cn^{1/16},\qquad
|\mathfrak S(n)-\mathfrak S_P(n)|\le Cn^{1/16}/P^{3/4}.
$$

[ModelError](Goldbach19/ModelError.lean) combines these estimates on $X<n\le 2X$ when $X\le P^2$. The error per coefficient is at most $6CX^{11/16}$. Summing the squares over $X$ integers gives exponent $1+2(11/16)=19/8$. The paper proves a sharper bound for this term. [The Lean result](Goldbach19/FareyTransfer.lean#L21) requires no GRH. Its left side involves the Fourier coefficients of $G$, **not** the Mangoldt convolution $R(n)$.

In [FareyTransfer](Goldbach19/FareyTransfer.lean), $P=\lfloor\sqrt{4X}\rfloor$ and the weights of $T$ and $S$ are formed with the same cutoff, which equals one on $[0,1/2]$ and vanishes on $[1,\infty)$. Given a cell map taking $t$ to a pair $(q,a)$, Lean uses the local term $\mu(q)T(t-a/q)/\varphi(q)$ and the discrepancy $S-M$. No geometry of the map is needed for the transfer. In particular, the file does not construct the paper's mediant partition.

The [remaining hypothesis](Goldbach19/FareyTransfer.lean#L93) requires square integrability of the three functions $D^2,MD,M^2-G$ and upper bounds $B$ for their squared norms. It implies

$$
\sum_{X<n\le2X}|R(n)-n\mathfrak S(n)|^2
\le 5(4B+KX^{19/8}).
$$

For $B=AX^{19/8+\varepsilon}$ the conditional mean square and exceptional count follow. The [actual Lean output](../verification/lean/scope.log) shows both the definition of the assumption and where it enters these theorems. The existence of cell assignments satisfying the three estimates at every sufficiently large integer scale is open in this development.

## Missing analytic and combinatorial steps

| Paper | What the Lean project still needs |
|---|---|
| §2 | Derive the all-residue bound including the derivative for the chosen smooth weight under Dirichlet GRH. Establish the high-value set, its separation and its bounds on every required grid. |
| §§3–4 | Pass from the finite identity to the decomposition with common coefficients. Prove the bilinear bound, grouping, prime extraction and sample estimates on that same set. |
| §§5–6 | Produce a graph from those actual incidences. Supply the degree, lattice, rational approximation and path multiplicity bounds for that graph. Verify the five estimates and the remaining limiting inequalities on a common sequence of scales. |
| Proposition 6.2 | Deduce the integral fourth-moment estimate for the Farey discrepancy from the preceding argument. |
| §7 | Supply the paper's cell map and prove the mixed and model-extension estimates with uniform constants. Match the integer-scale formal statement to the full range of the paper. |

In particular, [EndpointPowers.Params.fourth_bound](Goldbach19/EndpointPowers.lean#L317) concerns a real-valued expression in the limiting exponents. Its input includes a comparison on a row. No function on the circle occurs in its conclusion. [PathArithmetic](Goldbach19/PathArithmetic.lean) and [GraphBounds](Goldbach19/GraphBounds.lean) prove integer and finite graph lemmas under their own hypotheses. They are not used to prove the existence of the functions or estimates in `HasFourierBounds`.

A related [external Lean theorem on exponential weights](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/af7ca74cd72348f7786722e0e3f59ae2cc05890b/lean/Conjectures/Goldbach/KcDeviationGridMeanSquare/Lemma5Grid.lean#L971) uses GRH and subtracts a polar term. Its weight, main term and derivative coverage differ from Lemma 2.1. The paper gives its own proof of the latter.

A successful build checks that Lean accepted the declarations with their stated assumptions. An axiom inspection reports logical dependencies and leaves hypotheses in the statement untouched.
