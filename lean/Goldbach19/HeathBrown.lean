import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The finite Heath-Brown identity

In the ring of real arithmetic functions, multiplication is Dirichlet convolution,
`1` is the unit mass at one, and `zeta` is constant one on the positive integers.
The theorem `identity` allows any cutoff and order. The specialization
`identity_forty` uses the cutoff and scale in the paper for every `Y ≥ 16`.
-/

namespace Goldbach19.HeathBrown

open ArithmeticFunction Finset

/-- The Möbius function cut off at the inclusive integer threshold `T`. -/
noncomputable def truncatedMoebius (T : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d ≤ T then (moebius d : ℝ) else 0, by simp⟩

theorem truncatedMoebius_apply (T d : ℕ) :
    truncatedMoebius T d = if d ≤ T then (moebius d : ℝ) else 0 := rfl

/-- The full Möbius inversion formula still applies at every index up to `T`. -/
theorem defect_eq_zero {T n : ℕ} (hn : n ≤ T) :
    (1 - truncatedMoebius T * zeta) n = 0 := by
  have h : (truncatedMoebius T * zeta) n =
      ((moebius : ArithmeticFunction ℝ) * zeta) n := by
    rw [coe_mul_zeta_apply, coe_mul_zeta_apply]
    refine sum_congr rfl fun d hd => ?_
    rw [truncatedMoebius_apply, ite_eq_left ((Nat.divisor_le hd).trans hn), intCoe_apply]
  rw [sub_apply, h, coe_moebius_mul_coe_zeta, sub_self]

private theorem mul_eq_zero_below {f g : ArithmeticFunction ℝ} {a b : ℕ}
    (hf : ∀ i < a, f i = 0) (hg : ∀ j < b, g j = 0)
    {n : ℕ} (hn : n < a * b) : (f * g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun p hp => ?_
  by_cases hi : p.1 < a
  · rw [hf _ hi, zero_mul]
  have hj : p.2 < b := by
    by_contra! hj
    exact hn.not_ge ((Nat.mul_le_mul (le_of_not_gt hi) hj).trans_eq
      (Nat.mem_divisorsAntidiagonal.mp hp).1)
  rw [hg _ hj, mul_zero]

/-- A nonzero term of this power requires `k` factors, each at least `T + 1`. -/
theorem defect_pow_eq_zero (T k : ℕ) {n : ℕ} (hn : n < (T + 1) ^ k) :
    ((1 - truncatedMoebius T * zeta) ^ k) n = 0 := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hn
    rw [Nat.lt_one_iff.mp hn, ArithmeticFunction.map_zero]
  | succ k ih =>
    rw [pow_succ] at hn ⊢
    exact mul_eq_zero_below (fun _ hi => ih hi)
      (fun _ hj => defect_eq_zero (Nat.le_of_lt_succ hj)) hn

private theorem binomial {R : Type*} [CommRing R] (f : R) (k : ℕ) :
    1 - (1 - f) ^ k =
      ∑ j ∈ Icc 1 k, (-1 : R) ^ (j - 1) * (k.choose j : R) * f ^ j := by
  have hr : range (k + 1) = insert 0 (Icc 1 k) := by
    ext j
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [sub_eq_add_neg 1 f, add_comm 1, add_pow, hr, sum_insert (by simp),
    pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, one_mul, one_mul,
    sub_add_eq_sub_sub, sub_self, zero_sub, ← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  obtain _ | i := j
  · simp at hj
  rw [neg_pow, one_pow, Nat.succ_sub_one, pow_succ (-1 : R) i]
  ring

/-- The unrestricted arithmetic-function identity, keeping the error term on the left. -/
theorem expansion (f : ArithmeticFunction ℝ) (k : ℕ) :
    (1 - (1 - f * zeta) ^ k) * vonMangoldt =
      ∑ j ∈ Icc 1 k, ((-1 : ℝ) ^ (j - 1) * (k.choose j : ℝ)) •
        (f ^ j * (zeta : ArithmeticFunction ℝ) ^ (j - 1) * log) := by
  rw [binomial, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  obtain _ | i := j
  · simp at hj
  have hsmul (c : ℝ) (g : ArithmeticFunction ℝ) :
      c • g = algebraMap ℝ (ArithmeticFunction ℝ) c * g := Algebra.smul_def c g
  rw [Nat.succ_sub_one, hsmul, map_mul, map_pow, map_neg, map_one, map_natCast,
    mul_pow, pow_succ (zeta : ArithmeticFunction ℝ) i, ← zeta_mul_vonMangoldt]
  ac_rfl

/-- The exact finite identity for any truncation and any convolution order. -/
theorem identity (T k : ℕ) {n : ℕ} (hn : n < (T + 1) ^ k) :
    vonMangoldt n = ∑ j ∈ Icc 1 k, (-1 : ℝ) ^ (j - 1) * (k.choose j : ℝ) *
      (truncatedMoebius T ^ j * (zeta : ArithmeticFunction ℝ) ^ (j - 1) * log) n := by
  have hz : ((1 - truncatedMoebius T * zeta) ^ k * vonMangoldt) n = 0 :=
    mul_eq_zero_below (fun _ hi => defect_pow_eq_zero T k hi)
      (b := 1) (fun j hj => by rw [Nat.lt_one_iff.mp hj, ArithmeticFunction.map_zero])
      (by rwa [mul_one])
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) (expansion (truncatedMoebius T) k)
  simpa only [sub_mul, one_mul, sub_apply, hz, sub_zero, sum_apply, smul_apply, smul_eq_mul]
    using h

/-- The paper's cutoff at the real number `Q^(1/16)`. -/
noncomputable def paperMoebius (Q : ℝ) : ArithmeticFunction ℝ :=
  truncatedMoebius ⌊Q ^ (1 / 16 : ℝ)⌋₊

theorem paperMoebius_apply {Q : ℝ} (hQ : 0 ≤ Q) (d : ℕ) :
    paperMoebius Q d =
      if (d : ℝ) ≤ Q ^ (1 / 16 : ℝ) then (moebius d : ℝ) else 0 := by
  simp only [paperMoebius, truncatedMoebius_apply, Nat.le_floor_iff (Real.rpow_nonneg hQ _)]

private theorem cutoff_bound {Q : ℝ} (hQ : 0 ≤ Q) {n : ℕ}
    (hn : (n : ℝ) ≤ Q ^ (5 / 2 : ℝ)) :
    n < (⌊Q ^ (1 / 16 : ℝ)⌋₊ + 1) ^ 40 := by
  have h : (n : ℝ) < ((⌊Q ^ (1 / 16 : ℝ)⌋₊ : ℝ) + 1) ^ 40 := by
    calc
      (n : ℝ) ≤ Q ^ (5 / 2 : ℝ) := hn
      _ = (Q ^ (1 / 16 : ℝ)) ^ 40 := by
        rw [← Real.rpow_mul_natCast hQ]
        norm_num
      _ < _ := pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (by positivity) (by norm_num)
  exact_mod_cast h

/-- Even the endpoint `Q^(5/2)` is excluded from the support of the fortieth power. -/
theorem defect_pow_forty {Q : ℝ} (hQ : 0 ≤ Q) {n : ℕ}
    (hn : (n : ℝ) ≤ Q ^ (5 / 2 : ℝ)) :
    ((1 - paperMoebius Q * zeta) ^ (40 : ℕ)) n = 0 :=
  defect_pow_eq_zero _ 40 (cutoff_bound hQ hn)

/-- An explicit sufficient lower limit for `Y` when `Q = ⌊√Y⌋`. -/
theorem scale_lt {Y : ℝ} (hY : 16 ≤ Y) :
    Y < (⌊√Y⌋₊ : ℝ) ^ (5 / 2 : ℝ) := by
  let Q := (⌊√Y⌋₊ : ℝ)
  have hs : ((4 : ℕ) : ℝ) ≤ √Y := Real.le_sqrt_of_sq_le (by norm_num; exact hY)
  have hQ : 4 ≤ Q := by
    unfold Q
    exact_mod_cast Nat.le_floor hs
  have hQ' : 0 < Q := by linarith
  have hsQ : 2 ≤ √Q := Real.le_sqrt_of_sq_le (by norm_num; exact hQ)
  calc
    Y = (√Y) ^ 2 := (Real.sq_sqrt (by linarith)).symm
    _ < (Q + 1) ^ 2 :=
      pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (Real.sqrt_nonneg Y) (by norm_num)
    _ ≤ Q ^ 2 * 2 := by nlinarith
    _ ≤ Q ^ 2 * √Q := mul_le_mul_of_nonneg_left hsQ (sq_nonneg _)
    _ = Q ^ (5 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_add hQ']
      norm_num

/-- The paper's identity with the original `Q = ⌊√Y⌋` and every index through `Y`. -/
theorem identity_forty {Y : ℝ} (hY : 16 ≤ Y) {n : ℕ} (hn : (n : ℝ) ≤ Y) :
    vonMangoldt n = ∑ j ∈ Icc 1 40, (-1 : ℝ) ^ (j - 1) * (Nat.choose 40 j : ℝ) *
      (paperMoebius ⌊√Y⌋₊ ^ j * (zeta : ArithmeticFunction ℝ) ^ (j - 1) * log) n :=
  identity _ 40 (cutoff_bound (Nat.cast_nonneg _) (hn.trans (scale_lt hY).le))

end Goldbach19.HeathBrown
