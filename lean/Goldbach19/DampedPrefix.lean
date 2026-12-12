import Goldbach19.DampedEnergy

/-!
# Recovering prefix sums by multiplication with a geometric series

The product calculation adapts square_series_coefficient in
GrhGoldbachExceptionDensity.lean (CGandGameEngineLearner/goldbach-proofs
af7ca74c, Apache License 2.0, see Conjectures/LICENSE).
-/

namespace Goldbach19.Damped

open GoldbachDensity GoldbachDensityCircle AddCircle Finset MeasureTheory

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def damp (X : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  (rate X : ℂ) ^ n * a n

variable {a : ℕ → ℂ} {X : ℝ}

theorem prefix_coeff (hx : 0 < X) (ha : Summable (fun n => ‖damp X a n‖)) (m : ℕ) :
    fourierCoeff (fun t => positiveFrequencySeries (damp X a) t * geom X t) (m : ℤ) =
      (rate X : ℂ) ^ m * ∑ j ∈ range (m+1), a j := by
  let g (n : ℕ) := (rate X : ℂ) ^ n
  let c (n : ℕ) := ∑ j ∈ range (n+1), damp X a j * g (n-j)
  have hg : Summable (fun n => ‖g n‖) := geom_summable hx
  have hc : Summable (fun n => ‖c n‖) := summable_norm_sum_mul_range_of_summable_norm ha hg
  have he : (fun t => positiveFrequencySeries (damp X a) t * geom X t) =
      positiveFrequencySeries c := by
    funext t
    rw [← geom_eq hx]
    let v (n : ℕ) := damp X a n * fourier (n:ℤ) t
    let w (n : ℕ) := g n * fourier (n:ℤ) t
    have hv : Summable (fun n => ‖v n‖) := by simpa [v] using ha
    have hw : Summable (fun n => ‖w n‖) := by simpa [w] using hg
    change (∑' n, v n) * (∑' n, w n) = _
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hv hw]
    apply tsum_congr
    intro n
    dsimp only [c,positiveFrequencySeries]
    rw [sum_mul]
    apply sum_congr rfl
    intro j hj
    have H : (j:ℤ) + (↑(n-j):ℤ) = n := by have := mem_range.mp hj; omega
    rw [← H, fourier_add]
    dsimp only [v,w]
    ring
  rw [he, series_coefficient_nat hc, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hh : (rate X : ℂ) ^ m = (rate X : ℂ) ^ j * (rate X : ℂ) ^ (m-j) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [hh]
  unfold damp g
  ring

theorem prefix_energy (hx : 0 < X) (ha : Summable (fun n => ‖damp X a n‖))
    (N : ℕ) (hN : (N : ℝ) ≤ 4*X) :
    (∑ m ∈ range N, ‖∑ j ∈ range (m+1), a j‖^2) ≤
      Real.exp 4 ^ 2 * ∫ t, ‖positiveFrequencySeries (damp X a) t * geom X t‖^2 ∂haarAddCircle := by
  let F := fun t => positiveFrequencySeries (damp X a) t * geom X t
  have hg : Continuous (geom X) := by
    rw [← funext (geom_eq hx)]
    exact series_continuous (geom_summable hx)
  have hf : MemLp F 2 haarAddCircle :=
    ((series_continuous ha).mul hg).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (nat_fourier_bessel (range N) F hf) (sq_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  have hm' : (m:ℝ) ≤ 4*X := (show (m:ℝ) ≤ N by exact_mod_cast (mem_range.mp hm).le).trans hN
  have he : 1 ≤ Real.exp 4 * rate X ^ m := by
    rw [rate_pow, ← Real.exp_add, Real.one_le_exp_iff, neg_div]
    linarith only [(div_le_iff₀ hx).mpr hm']
  unfold F
  rw [prefix_coeff hx ha, ← mul_pow, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (rate_pos X), ← mul_assoc]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) he) 2

end Goldbach19.Damped
