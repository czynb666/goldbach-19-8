# Which Goldbach estimate is being compared?

This comparison concerns the statements in the cited versions as read on 12 December 2026. It does not certify their proofs or establish priority. The target here is the [first theorem of the manuscript](../paper/src/introduction.tex) under primitive Dirichlet GRH. The [Lean implication](../lean/Goldbach19.lean#L203-L215) also assumes a uniform product count.

| Quantity | Bound stated, suppressing an arbitrary positive power loss | Source |
|---|---|---|
| Even integers up to $X$ with no prime pair | $X^{29/225}$ | [Droll, Theorem 1.1](https://hexagonmath.org/pdf/2611.01394v1#page=2) |
| Even $n\in[X,2X]$ with fewer than $n/(768000\log^2 n)$ ordered prime pairs | $X^{83/641}$ | [Droll, Theorem 1.3](https://hexagonmath.org/pdf/2611.01394v1#page=3) |
| Even integers with weighted prime-pair count below $49\%$ of the main term, including exceptions | $X^{69/200}$ | [Alpha Squared Labs, conditional theorems](https://github.com/alpha-squared-labs/Lean-Goldbach/blob/a6bda044bbd8c179aca1031c19e93a379beed934/LeanGoldbach/CubeRootExceptionalSet.lean#L203-L214) |
| $\sum_{X<n\le 2X}\lvert R(n)-n\mathfrak S(n)\rvert^2$ with von Mangoldt weights, including powers | $X^{19/8}$ | [This manuscript](../paper/src/introduction.tex#L18-L30) |

The first three rows concern counts. The exceptional-set corollary of the last row has exponent $3/8$, weaker than the two earlier exceptional-set bounds. For example, the lower threshold of $49\%$ allows the weighted count at an individual integer to be twice its predicted value. The count gives no direct control of that excess. The mean square would bound the number of errors of either sign larger than $X^{3/4}$ by $O_\varepsilon(X^{7/8+\varepsilon})$. [Lean checks the implication for every positive threshold](../lean/Goldbach19.lean#L218-L237) with the same extra premise.

## Droll

[Section 1.3](https://hexagonmath.org/pdf/2611.01394v1#page=4) centers the prime weights using a Ramanujan model. A deficit on a proposed subset of exceptions forces concentration on a large spectrum of that set. The additive energy in Theorem 1.2 concerns such subsets. The [detailed argument](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/main/papers/goldbach-exceptional-set-detailed-proofs.pdf) also uses progression variances and moments of rational fractions. The estimates we located there do not directly bound the total squared error in the last row. The author invokes a formal Dirichlet zero-line result in Theorems 1.1–1.3. The additional Kloosterman hypothesis in Theorem 1.4 belongs to a different exponent.

## The signed square in Alpha Squared Labs

We read [revision a6bda044](https://github.com/alpha-squared-labs/Lean-Goldbach/tree/a6bda044bbd8c179aca1031c19e93a379beed934). This comparison uses the source and did not rebuild the external project. With the [damped Mangoldt series](https://github.com/alpha-squared-labs/Lean-Goldbach/blob/a6bda044bbd8c179aca1031c19e93a379beed934/LeanGoldbach/Basic.lean#L347-L350) $F$, the [signed comparison](https://github.com/alpha-squared-labs/Lean-Goldbach/blob/a6bda044bbd8c179aca1031c19e93a379beed934/LeanGoldbach/CubeRootArcs.lean#L78-L121) $T$, its cross term $U$ and their combined major-arc reference $M$, the project bounds the squared norm of

$$
E=F^2-(T^2+2U)-M.
$$

The [moment statement](https://github.com/alpha-squared-labs/Lean-Goldbach/blob/a6bda044bbd8c179aca1031c19e93a379beed934/LeanGoldbach/CubeRootReduction.lean#L198-L202) has exponent $5/2-\delta+\eta$. The [parameter choice](https://github.com/alpha-squared-labs/Lean-Goldbach/blob/a6bda044bbd8c179aca1031c19e93a379beed934/LeanGoldbach/CubeRootModel.lean#L21-L44) and [gap](https://github.com/alpha-squared-labs/Lean-Goldbach/blob/a6bda044bbd8c179aca1031c19e93a379beed934/LeanGoldbach/CubeRootModel.lean#L65-L76) give $469/200$ up to arbitrary loss in the $69/200$ case. This exponent is numerically smaller than $19/8$. The [counting step](https://github.com/alpha-squared-labs/Lean-Goldbach/blob/a6bda044bbd8c179aca1031c19e93a379beed934/LeanGoldbach/CubeRootReduction.lean#L334-L338) detects a negative coefficient of $E$ at integers with few representations.

Writing $d(n)=\exp(-n/X)$ and taking Fourier coefficients gives the exact comparison

$$
d(n)(R(n)-n\mathfrak S(n))=\widehat E(n)+
\left(\widehat{T^2+2U+M}(n)-d(n)n\mathfrak S(n)\right).
$$

The damping is bounded below by $e^{-2}$ on the interval. Bessel controls the sum of squares of the first term. To use this argument for the last row one still needs an estimate for the parenthesized remainder. The [more general square estimate](https://github.com/alpha-squared-labs/Lean-Goldbach/blob/a6bda044bbd8c179aca1031c19e93a379beed934/LeanGoldbach/SquareError.lean#L842-L847) explicitly assumes a height budget for its pair of signals.

The [simpler $2/5$ argument](https://github.com/alpha-squared-labs/Lean-Goldbach/blob/a6bda044bbd8c179aca1031c19e93a379beed934/LeanGoldbach/TwoFifths.lean#L19-L33) uses the emptiness of a central interval. At endpoint saving $s$ the interval is $(1/2-3s,2s)$. It is empty at $1/10$, equals $(1/8,1/4)$ at the prospective saving $1/8$, and equals $(7/200,31/100)$ at $31/200$. These last two observations rule out that particular emptiness argument. They do not preclude a new bound for the remainder.

A related [minor-arc fourth moment of Aquila, Lemma 2.1](https://hexagonmath.org/pdf/2612.00021v1#page=3), uses the comparison input in (2.1) and has exponent $12/5$ up to arbitrary loss. Its weight, domain and exponent differ from those of our proposed bound. Aquila's [mean-square paper](https://hexagonmath.org/pdf/2611.00850v1#page=1) concerns lower bounds.
