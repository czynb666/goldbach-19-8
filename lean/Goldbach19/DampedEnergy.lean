import Goldbach19.DampedKernel

/-! # A logarithmic integral for the damped prefix sums -/

namespace Goldbach19.Damped

open GoldbachDensity GoldbachDensityCircle AddCircle Finset MeasureTheory

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {X A : ℝ}

private theorem log_integral (hx : 0 < X) :
    (∫ s : ℝ in -(1/2)..(1/2), (X * |s| + 1)⁻¹) =
      2 * (X⁻¹ * Real.log (X * (1/2) + 1)) := by
  let f (s : ℝ) := (X * |s| + 1)⁻¹
  have hf : Continuous f := by
    have hcont : Continuous (fun s : ℝ => X * |s| + 1) :=
      (continuous_const.mul continuous_id.abs).add continuous_const
    exact hcont.inv₀ (fun s => by dsimp; positivity)
  have he : (∫ s in -(1/2)..0, f s) = ∫ s in (0:ℝ)..(1/2), f s := by
    simpa only [neg_zero,f,abs_neg] using
      (intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1/2) f).symm
  have hp : (∫ s in (0:ℝ)..(1/2), f s) = ∫ s : ℝ in 0..(1/2), (X * s + 1)⁻¹ := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
    exact fun x h => by simp only [f,abs_of_nonneg h.1]
  change (∫ s in -(1/2)..(1/2), f s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0:ℝ))
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _), he, ← two_mul, hp]
  have hz : (0:ℝ) ∉ Set.uIcc (X * 0 + 1) (X * (1/2) + 1) := by
    rw [Set.uIcc_of_le (by linarith)]
    simp
  rw [intervalIntegral.integral_comp_mul_add (fun x : ℝ => x⁻¹) hx.ne' 1, integral_inv hz]
  simp

theorem weighted_integral (hX : 4096 ≤ X) {F : AddCircle (1:ℝ) → ℂ}
    (h : ∀ s : ℝ, ‖F (s : AddCircle (1:ℝ))‖ ≤ A * Real.sqrt (1 + X * |s|)) :
    (∫ t, ‖F t * geom X t‖ ^ 2 ∂haarAddCircle) ≤ 4608 * A^2 * X * X ^ (1/144 : ℝ) := by
  have hx : 0 < X := by linarith
  have hx' : 1 ≤ X := by linarith
  let g (s : ℝ) := 16 * A^2 * X^2 * (X * |s| + 1)⁻¹
  have hg : Continuous g := by
    apply continuous_const.mul
    have hcont : Continuous (fun s : ℝ => X * |s| + 1) :=
      (continuous_const.mul continuous_id.abs).add continuous_const
    exact hcont.inv₀ (fun s => by dsimp; positivity)
  have hm (s : ℝ) (hs : |s| ≤ 1/2) :
      ‖F (s : AddCircle (1:ℝ)) * geom X (s : AddCircle (1:ℝ))‖^2 ≤ g s := by
    rw [norm_mul]
    apply (pow_le_pow_left₀ (by positivity)
      (mul_le_mul (h s) (geom_decay hx' hs) (norm_nonneg _) ((norm_nonneg _).trans (h s))) 2).trans_eq
    unfold g
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), add_comm (X*|s|)]
    have hp : 0 < 1 + X * |s| := by positivity
    field_simp
    ring
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul, ← AddCircle.integral_preimage 1 (-(1/2)),
    show (-(1/2):ℝ) + 1 = 1/2 by norm_num]
  apply le_trans (b := ∫ s in -(1/2)..(1/2), g s)
  · rw [intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)]
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (hg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hm s (abs_le.mpr ⟨hs.1.le,hs.2⟩)
  unfold g
  rw [intervalIntegral.integral_const_mul, log_integral hx]
  have hlog : Real.log (X * (1/2) + 1) ≤ 144 * X ^ (1/144 : ℝ) := by
    apply (Real.log_le_log (by positivity) (show X * (1/2) + 1 ≤ X by linarith)).trans
    linarith only [Real.log_le_rpow_div hx.le (by norm_num : (0:ℝ)<1/144)]
  calc
    _ = 32 * A^2 * X * Real.log (X * (1/2) + 1) := by field_simp; ring
    _ ≤ 32 * A^2 * X * (144 * X ^ (1/144 : ℝ)) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by ring

end Goldbach19.Damped
