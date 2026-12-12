import Mathlib

/-!
# From symmetric interval bounds to a logarithmic integral estimate

After reflecting the negative half of the interval, subtract the linear
majorant from the primitive. Dividing this nonpositive difference by the
weight denominator gives a correction term with the desired boundary sign.
-/

namespace Goldbach19.Additive

open MeasureTheory

private lemma reflect_integral {F : ℝ → ℝ} (hF : Continuous F) (r : ℝ) :
    (∫ x in -r..r, F x) = ∫ x in 0..r, F (-x) + F x := by
  have hn : Continuous (fun x => F (-x)) := hF.comp continuous_neg
  rw [intervalIntegral.integral_add (hn.intervalIntegrable _ _) (hF.intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg F, neg_zero]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)).symm

private lemma weighted_primitive {Y A T : ℝ} {f : ℝ → ℝ}
    (hY : 0 ≤ Y) (hT : 0 < T) (hf : Continuous f)
    (hbound : ∀ r : ℝ, 0 < r → r ≤ T → (∫ x in 0..r, f x) ≤ A * Y * r) :
    (∫ x in 0..T, f x / (1 + Y * x)) ≤ A * Real.log (1 + Y * T) := by
  let D (x : ℝ) := 1 + Y * x
  let H (x : ℝ) := (∫ u in 0..x, f u) - A * Y * x
  have hD (x : ℝ) (hx : 0 ≤ x) : 0 < D x := by unfold D; positivity
  have hH (x : ℝ) (hx : 0 < x) (hxT : x ≤ T) : H x ≤ 0 :=
    sub_nonpos.mpr (hbound x hx hxT)
  -- The correction H / D is nonpositive. Its contribution -H Y / D²
  -- to the derivative is nonnegative.
  let G (x : ℝ) := A * Real.log (D x) + H x / D x
  let G' (x : ℝ) := f x / D x - H x * Y / D x ^ 2
  have hG (x : ℝ) (hx : 0 ≤ x) : HasDerivAt G (G' x) x := by
    have hd : HasDerivAt D Y x := by
      simpa only [D, mul_one] using ((hasDerivAt_id' x).const_mul Y).const_add 1
    have hlin : HasDerivAt (fun t => A * Y * t) (A * Y) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (A * Y)
    have hh : HasDerivAt H (f x - A * Y) x :=
      (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
        (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).fun_sub hlin
    have hne := (hD x hx).ne'
    have hder := ((hd.log hne).const_mul A).fun_add (hh.fun_div hd hne)
    have heq : G' x = A * (Y / D x) + ((f x - A * Y) * D x - H x * Y) / D x ^ 2 := by
      unfold G'
      field_simp
      ring
    rw [heq]
    exact hder
  have hcont : ContinuousOn G (Set.Icc 0 T) :=
    fun x hx => (hG x hx.1).continuousAt.continuousWithinAt
  have hweight : ContinuousOn (fun x => f x / D x) (Set.Icc 0 T) :=
    hf.continuousOn.div (by unfold D; fun_prop) (fun x hx => (hD x hx.1).ne')
  calc
    (∫ x in 0..T, f x / (1 + Y * x)) ≤ G T - G 0 := by
      refine intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g' := G') hT.le
        hcont (fun x hx => (hG x hx.1.le).hasDerivWithinAt) hweight.integrableOn_Icc ?_
      intro x hx
      exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (hH x hx.1 hx.2.le) hY) (sq_nonneg _)))
    _ ≤ A * Real.log (1 + Y * T) := by
      have hzero : G 0 = 0 := by simp [G, H, D]
      rw [hzero, sub_zero]
      exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
        (hH T hT le_rfl) (hD T hT.le).le)

/-- Cumulative control on every centered interval gives the weighted bound
with absolute constant one. -/
theorem cumulative :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y A : ℝ) (F : ℝ → ℝ), 4 ≤ Y → 0 ≤ A →
      Continuous F → (∀ u, 0 ≤ F u) →
      (∀ r : ℝ, 0 < r → r ≤ 1/2 → (∫ u in -r..r, F u) ≤ A * Y * r) →
      (∫ u : ℝ in -(1/2)..(1/2), F u / (1+Y*|u|)) ≤ C * A * Real.log (3*Y) := by
  refine ⟨1, one_pos, ?_⟩
  intro Y A F hY hA hF _ hbound
  have hY0 : 0 ≤ Y := by linarith
  let f (x : ℝ) := F (-x) + F x
  have hf : Continuous f := (hF.comp continuous_neg).add hF
  have hw : Continuous (fun x => F x / (1 + Y * |x|)) :=
    hF.div (by fun_prop) (fun x => by positivity)
  have ht : (0 : ℝ) < 1/2 := by norm_num
  rw [reflect_integral hw, one_mul]
  calc
    _ = ∫ x in (0 : ℝ)..(1/2), f x / (1 + Y * x) := by
      apply intervalIntegral.integral_congr_Ioo_of_le ht.le
      intro x hx
      simp only [f, abs_neg, abs_of_pos hx.1, add_div]
    _ ≤ A * Real.log (1 + Y * (1/2)) := by
      apply weighted_primitive hY0 ht hf
      intro r hr hrT
      simpa only [reflect_integral hF, f] using hbound r hr hrT
    _ ≤ A * Real.log (3 * Y) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hA


end Goldbach19.Additive
