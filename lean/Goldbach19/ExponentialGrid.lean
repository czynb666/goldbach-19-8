import Conjectures.Goldbach.KcDeviationGridMeanSquare.Lemma5Grid
import Goldbach19.DampedShort

/-! # An exponential grid with the full geometric main term -/

namespace Goldbach19.Additive

open GoldbachDensity GoldbachDensityCircle KcDeviation Damped AddCircle Finset MeasureTheory

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def residual (Y : ℝ) (q a : ℕ) [NeZero q] (t : AddCircle (1:ℝ)) : ℂ :=
  positiveFrequencySeries (mangoldtWeight Y) (t + ((a / (q : ℝ) : ℝ) : AddCircle (1:ℝ))) -
    ramanujanCoeff q a * (geom Y t - 1)

variable {Y r : ℝ}

theorem coeff_le (q a : ℕ) [NeZero q] : ‖ramanujanCoeff q a‖ ≤ 1 := by
  let g := fun u : (ZMod q)ˣ => rationalAdditivePhase q a u
  have hh := charCoefficient_sq_sum g (fun u => norm_rationalAdditivePhase q a u)
  have h : ‖charCoefficient g 1‖^2 ≤ 1 := by
    rw [← hh]
    exact single_le_sum (f := fun χ => ‖charCoefficient g χ‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ 1)
  change ‖charCoefficient g 1‖ ≤ 1
  nlinarith

theorem log_ge_one (hY : 4 ≤ Y) : 1 ≤ Real.log (3*Y) :=
  (Real.le_log_iff_exp_le (by linarith : 0 < 3*Y)).mpr (by linarith [Real.exp_one_lt_d9])

theorem continuous_geom (hy : 0 < Y) : Continuous (geom Y) := by
  rw [← funext (geom_eq hy)]
  exact series_continuous (geom_summable hy)

theorem residual_continuous (hY : 1 ≤ Y) (q a : ℕ) [NeZero q] :
    Continuous (residual Y q a) := by
  have h := series_continuous (mangoldtWeight_summable hY)
  exact (h.comp (continuous_id.add continuous_const)).sub
    (continuous_const.mul ((continuous_geom (by linarith : 0 < Y)).sub continuous_const))

private theorem phase_positive (hy : 0 < Y) (u : ℝ) : 0 < ‖phase Y u‖ := by
  apply lt_of_lt_of_le _ (Complex.re_le_norm _)
  rw [phase_re]
  positivity

theorem pole_uniform (hY : 4 ≤ Y) {u : ℝ} (hu : |u| ≤ 1/2) :
    ‖geom Y (u : AddCircle (1:ℝ)) - 1 - (wLine Y u)⁻¹‖ ≤ 321 := by
  have hy : 0 < Y := by linarith
  have hp := phase_positive hy u
  change ‖geom Y (u : AddCircle (1:ℝ)) - 1 - (phase Y u)⁻¹‖ ≤ _
  by_cases hs : |u| ≤ 1/64
  · have hb : Y⁻¹ ≤ 1/4 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hY
    rw [geom_phase hy]
    exact (pole_error hp (by linarith [phase_bound hy u])).trans (by norm_num)
  have hi : |u| ≤ ‖phase Y u‖ := by
    apply le_trans _ (Complex.abs_im_le_norm _)
    have him : (phase Y u).im = -(2 * Real.pi * u) := by
      norm_num [phase,Complex.mul_re]
    rw [him,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
  have h1 : ‖(phase Y u)⁻¹‖ ≤ 64 := by
    rw [norm_inv, inv_le_iff_one_le_mul₀ hp]
    linarith
  have h2 : ‖geom Y (u : AddCircle (1:ℝ))‖ ≤ 256 := by
    apply (geom_decay (show 1 ≤ Y by linarith) hu).trans
    apply (div_le_iff₀ (by positivity : 0 < 1 + Y * |u|)).mpr
    linarith only [mul_le_mul_of_nonneg_left (lt_of_not_ge hs).le hy.le]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) h1).trans
  rw [norm_one]
  linarith


noncomputable def poleResidual (Y : ℝ) (q a : ℕ) [NeZero q] (u : ℝ) : ℂ :=
  positiveFrequencySeries (mangoldtWeight Y)
    ((u + (a:ℝ) / (q:ℝ) : ℝ) : AddCircle (1:ℝ)) - ramanujanCoeff q a * (wLine Y u)⁻¹

private theorem pole_continuous (hY : 1 ≤ Y) (q a : ℕ) [NeZero q] :
    Continuous (poleResidual Y q a) := by
  have hc : Continuous (fun u : ℝ => (u : AddCircle (1:ℝ))) := AddCircle.continuous_mk' 1
  have hw : Continuous (fun u : ℝ => wLine Y u) := by
    unfold wLine
    exact continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have hz : ∀ u, wLine Y u ≠ 0 := fun u => norm_pos_iff.mp
    (phase_positive (by linarith : 0 < Y) u)
  have h := series_continuous (mangoldtWeight_summable hY)
  exact (h.comp (hc.comp (continuous_id.add continuous_const))).sub
    (continuous_const.mul (hw.inv₀ hz))

private theorem pole_comparison (hY : 4 ≤ Y) (q a : ℕ) [NeZero q] {u : ℝ} (hu : |u| ≤ 1/2) :
    ‖residual Y q a (u : AddCircle (1:ℝ))‖^2 ≤ 2 * ‖poleResidual Y q a u‖^2 + 210000 := by
  have he : residual Y q a (u : AddCircle (1:ℝ)) = poleResidual Y q a u -
      ramanujanCoeff q a * (geom Y (u : AddCircle (1:ℝ)) - 1 - (wLine Y u)⁻¹) := by
    rw [residual,poleResidual,AddCircle.coe_add]
    ring
  have h : ‖residual Y q a (u : AddCircle (1:ℝ))‖ ≤ ‖poleResidual Y q a u‖ + 321 := by
    rw [he]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    exact add_le_add le_rfl
      ((mul_le_of_le_one_left (norm_nonneg _) (coeff_le q a)).trans (pole_uniform hY hu))
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  nlinarith only [sq_nonneg (‖poleResidual Y q a u‖ - 321)]

theorem periodic_grid (hg : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (Y r : ℝ), 4 ≤ Y → (q:ℝ) ≤ Y →
      0 < r → r ≤ 1/2 →
      (∫ u : ℝ in -r..r, ∑ a ∈ range q, ‖residual Y q a (u : AddCircle (1:ℝ))‖^2) ≤
        C * (q:ℝ) * Real.log (3*Y)^2 * Y * r := by
  obtain ⟨C,hC,h⟩ := lemma5_additive_grid_l2 hg
  refine ⟨2*C+420000, by positivity, ?_⟩
  intro q hq Y r hY hqY hr hr'
  have h1 : 1 ≤ Y := by linarith
  have h2 : 0 < Y := by linarith
  have hK := h q Y r (by linarith) hqY hr (by linarith)
  have hc : Continuous (fun u : ℝ => (u : AddCircle (1:ℝ))) := AddCircle.continuous_mk' 1
  let F (a : ℕ) (u : ℝ) := ‖residual Y q a (u : AddCircle (1:ℝ))‖^2
  let G (a : ℕ) (u : ℝ) := ‖poleResidual Y q a u‖^2
  have hf (a : ℕ) : Continuous (F a) := ((residual_continuous h1 q a).comp hc).norm.pow _
  have hl (a : ℕ) : Continuous (G a) := (pole_continuous h1 q a).norm.pow _
  have hi (a : ℕ) : (∫ u in -r..r, F a u) ≤ 2 * (∫ u in -r..r, G a u) + 420000*r := by
    have hg' : Continuous (fun u => 2 * G a u + 210000) :=
      (continuous_const.mul (hl a)).add continuous_const
    apply (intervalIntegral.integral_mono_on (by linarith : -r ≤ r)
      ((hf a).intervalIntegrable _ _) (hg'.intervalIntegrable _ _) ?_).trans_eq
    · rw [intervalIntegral.integral_add (show IntervalIntegrable (fun u => 2 * G a u) volume (-r) r from
        (continuous_const.mul (hl a)).intervalIntegrable _ _)
        (show IntervalIntegrable (fun _ => (210000:ℝ)) volume (-r) r from continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    intro u hu
    exact pole_comparison hY q a (abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩)
  rw [intervalIntegral.integral_finsetSum (f := F) (fun a _ => (hf a).intervalIntegrable _ _)]
  apply (sum_le_sum (s := range q) fun a _ => hi a).trans
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_range]
  have hh : (q:ℝ) * (420000*r) ≤ 420000 * (q:ℝ) * Real.log (3*Y)^2 * Y * r := by
    have hle : 1 ≤ Real.log (3*Y)^2 * Y :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (log_ge_one hY)) h1
    linarith only [mul_le_mul_of_nonneg_left hle (show 0 ≤ (q:ℝ)*r by positivity)]
  change (∑ a ∈ range q, ∫ u in -r..r, G a u) ≤ _ at hK
  linarith only [hh,hK]

end Goldbach19.Additive
