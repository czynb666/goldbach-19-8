import Goldbach19.ArcChoice

/-!
# The unweighted exponential sum with the paper's cutoff

Monotonicity on the nonnegative half-line suffices for the geometric
bound, including all coefficients in the transition from one to zero.
-/

namespace Goldbach19.ExtendedModel

open GoldbachDensityCircle AddCircle Finset

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem chord {b : ℝ} (hb : |b| ≤ 1 / 2) :
    4 * |b| ≤ ‖fourier 1 (b : AddCircle (1 : ℝ)) - 1‖ := by
  have hpi := Real.pi_pos
  have h := Real.mul_abs_le_abs_sin (x := Real.pi * b) (by
    rw [abs_mul, abs_of_pos hpi]
    nlinarith)
  rw [abs_mul, abs_of_pos hpi, ← mul_assoc, div_mul_cancel₀ _ hpi.ne'] at h
  rw [fourier_coe_apply, show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (b : ℂ) /
    ((1 : ℝ) : ℂ) = Complex.I * ((2 * Real.pi * b : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * Real.pi * b / 2 = Real.pi * b by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private theorem finite_variation (n : ℕ) (a : ℕ → ℝ) (ha : Antitone a)
    (h0 : a 0 = 1) (hn : a n = 0) (t : AddCircle (1 : ℝ)) :
    ‖(fourier 1 t - 1) * (∑ j ∈ range n, (a (j+1) : ℂ) * fourier ((j+1 : ℕ) : ℤ) t)‖ ≤ 2 := by
  let F := fun j : ℕ => (a j : ℂ) * fourier (j : ℤ) t
  let B := fun j : ℕ => ((a j - a (j+1) : ℝ) : ℂ) * fourier ((j+1 : ℕ) : ℤ) t
  have hB : ‖∑ j ∈ range n, B j‖ ≤ 1 := by
    apply (norm_sum_le _ _).trans
    calc
      _ = ∑ j ∈ range n, (a j - a (j+1)) := by
        apply sum_congr rfl
        intro j _
        have hh := sub_nonneg.mpr (ha (Nat.le_succ j))
        unfold B
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
        simp
      _ ≤ 1 := by rw [sum_range_sub', h0, hn, sub_zero]
  have hsum : ∑ j ∈ range n, F j = ∑ j ∈ range n, F (j+1) + 1 := by
    have h := (sum_range_succ F n).symm.trans (sum_range_succ' F n)
    simpa [F, hn, h0] using h
  have hdiff : ∑ j ∈ range n, B j =
      fourier 1 t * ∑ j ∈ range n, F j - ∑ j ∈ range n, F (j+1) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    simp only [F, B, Nat.cast_add, Nat.cast_one, fourier_add, Complex.ofReal_sub]
    ring
  rw [hsum] at hdiff
  change ‖(fourier 1 t - 1) * (∑ j ∈ range n, F (j+1))‖ ≤ 2
  rw [show (fourier 1 t - 1) * (∑ j ∈ range n, F (j+1)) =
      (∑ j ∈ range n, B j) - fourier 1 t by rw [hdiff]; ring]
  apply (norm_sub_le _ _).trans
  simpa using (show ‖∑ j ∈ range n, B j‖ + 1 ≤ 2 by linarith)

/-- A version of the geometric estimate with no division by the
displacement and hence valid also at the centre. -/
theorem kernel_decay {ψ : ℝ → ℝ} (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    {X : ℕ} (hX : 0 < X) {b : ℝ} (hb : |b| ≤ 1 / 2) :
    2 * |b| * ‖positiveFrequencySeries (weights ψ X) (b : AddCircle (1 : ℝ))‖ ≤ 1 := by
  let a := fun j : ℕ => ψ ((j : ℝ) / (4 * X))
  let t := (b : AddCircle (1 : ℝ))
  have hx : 0 < (4 : ℝ) * X := by positivity
  have hanti : Antitone a := by
    intro j k hjk
    exact hm (show 0 ≤ (j : ℝ) / (4 * X) by positivity)
      (show 0 ≤ (k : ℝ) / (4 * X) by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast hjk) hx.le)
  have h0 : a 0 = 1 := by simpa [a] using hψ.one 0 le_rfl (by norm_num)
  have hn : a (4*X) = 0 := by
    unfold a
    push_cast
    rw [div_self hx.ne', hψ.zero _ le_rfl]
  have he : positiveFrequencySeries (weights ψ X) t =
      ∑ j ∈ range (4*X), (a (j+1) : ℂ) * fourier ((j+1 : ℕ) : ℤ) t := by
    rw [positiveFrequencySeries, tsum_eq_sum (s := range (4*X + 1)), sum_range_succ']
    · simp [weights, a]
    · intro j hj
      have hle : (4 : ℝ) * X ≤ j := by
        have h := mt mem_range.mpr hj
        exact_mod_cast (show 4 * X ≤ j by omega)
      simp [weights, hψ.zero _ ((one_le_div hx).mpr hle)]
  have hh := finite_variation (4*X) a hanti h0 hn t
  rw [← he, norm_mul] at hh
  have ht := (mul_le_mul_of_nonneg_right (chord hb)
    (norm_nonneg (positiveFrequencySeries (weights ψ X) t))).trans hh
  change 2 * |b| * ‖positiveFrequencySeries (weights ψ X) t‖ ≤ 1
  linarith

end Goldbach19.ExtendedModel
