import Mathlib

namespace KcDeviation

open Real Complex MeasureTheory Set
open scoped Topology Interval

noncomputable section

def bump (t : ℝ) : ℝ :=
  4 * (Real.sin (Real.pi / 2 * (t + 1 / 2))) ^ 4

def bumpDeriv (t : ℝ) : ℝ :=
  8 * Real.pi * (Real.sin (Real.pi / 2 * (t + 1 / 2))) ^ 3 *
    Real.cos (Real.pi / 2 * (t + 1 / 2))

def bumpDeriv2 (t : ℝ) : ℝ :=
  4 * Real.pi ^ 2 * (Real.sin (Real.pi / 2 * (t + 1 / 2))) ^ 2 *
    (3 * (Real.cos (Real.pi / 2 * (t + 1 / 2))) ^ 2 -
      (Real.sin (Real.pi / 2 * (t + 1 / 2))) ^ 2)

lemma bump_nonneg (t : ℝ) : 0 ≤ bump t := by
  unfold bump; positivity

lemma bump_le_four (t : ℝ) : bump t ≤ 4 := by
  unfold bump
  have h2 : (Real.sin (Real.pi / 2 * (t + 1 / 2))) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have h3 : (Real.sin (Real.pi / 2 * (t + 1 / 2))) ^ 4 ≤ 1 := by
    have : (Real.sin (Real.pi / 2 * (t + 1 / 2))) ^ 4 = ((Real.sin (Real.pi / 2 * (t + 1 / 2))) ^ 2) ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg (Real.sin (Real.pi / 2 * (t + 1 / 2)))]
  linarith

lemma bump_ge_one_on {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 7 / 10) : 1 ≤ bump t := by
  unfold bump
  set θ := Real.pi / 2 * (t + 1 / 2)
  have hθ1 : Real.pi / 4 ≤ θ := by
    dsimp [θ]; nlinarith [Real.pi_pos]
  have hθ2 : θ ≤ 3 * Real.pi / 4 := by
    dsimp [θ]; nlinarith [Real.pi_pos]
  have hsin_ge : Real.sqrt 2 / 2 ≤ Real.sin θ := by
    by_cases hmid : θ ≤ Real.pi / 2
    · rw [← Real.sin_pi_div_four]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hmid hθ1
    · push Not at hmid
      have h1 : Real.pi / 4 ≤ Real.pi - θ := by linarith
      have h2 : Real.pi - θ ≤ Real.pi / 2 := by linarith
      rw [← Real.sin_pi_sub, ← Real.sin_pi_div_four]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h2 h1
  have hsq : (1 / 2 : ℝ) ≤ (Real.sin θ) ^ 2 := by
    have hnn : 0 ≤ Real.sqrt 2 / 2 := by positivity
    have h2 := mul_le_mul hsin_ge hsin_ge hnn (le_trans hnn hsin_ge)
    have hsq2 : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
      have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith
    nlinarith
  have h4 : (1 / 4 : ℝ) ≤ (Real.sin θ) ^ 4 := by
    have : (Real.sin θ) ^ 4 = ((Real.sin θ) ^ 2) ^ 2 := by ring
    rw [this]; nlinarith
  linarith

lemma bump_left : bump (-1 / 2) = 0 := by
  unfold bump; norm_num

lemma bump_right : bump (3 / 2) = 0 := by
  unfold bump
  have h : Real.pi / 2 * ((3 / 2 : ℝ) + 1 / 2) = Real.pi := by ring
  rw [h, Real.sin_pi]; norm_num

lemma bumpDeriv_left : bumpDeriv (-1 / 2) = 0 := by
  unfold bumpDeriv; norm_num

lemma bumpDeriv_right : bumpDeriv (3 / 2) = 0 := by
  unfold bumpDeriv
  have h : Real.pi / 2 * ((3 / 2 : ℝ) + 1 / 2) = Real.pi := by ring
  rw [h, Real.sin_pi]; norm_num

lemma hasDerivAt_bump (t : ℝ) : HasDerivAt bump (bumpDeriv t) t := by
  unfold bump bumpDeriv
  have hlin : HasDerivAt (fun u : ℝ => Real.pi / 2 * (u + 1 / 2)) (Real.pi / 2) t := by
    simpa [mul_one] using ((hasDerivAt_id t).add_const (1 / 2 : ℝ)).const_mul (Real.pi / 2)
  have hsin : HasDerivAt (fun u : ℝ => Real.sin (Real.pi / 2 * (u + 1 / 2)))
      (Real.cos (Real.pi / 2 * (t + 1 / 2)) * (Real.pi / 2)) t :=
    (Real.hasDerivAt_sin _).comp t hlin
  have hpow := (hsin.pow 4).const_mul (4 : ℝ)
  refine hpow.congr_deriv ?_
  ring

lemma hasDerivAt_bumpDeriv (t : ℝ) : HasDerivAt bumpDeriv (bumpDeriv2 t) t := by
  unfold bumpDeriv bumpDeriv2
  have hlin : HasDerivAt (fun u : ℝ => Real.pi / 2 * (u + 1 / 2)) (Real.pi / 2) t := by
    simpa [mul_one] using ((hasDerivAt_id t).add_const (1 / 2 : ℝ)).const_mul (Real.pi / 2)
  have hsin : HasDerivAt (fun u : ℝ => Real.sin (Real.pi / 2 * (u + 1 / 2)))
      (Real.cos (Real.pi / 2 * (t + 1 / 2)) * (Real.pi / 2)) t :=
    (Real.hasDerivAt_sin _).comp t hlin
  have hcos : HasDerivAt (fun u : ℝ => Real.cos (Real.pi / 2 * (u + 1 / 2)))
      (-Real.sin (Real.pi / 2 * (t + 1 / 2)) * (Real.pi / 2)) t :=
    (Real.hasDerivAt_cos _).comp t hlin
  have hmul := ((hsin.pow 3).const_mul (8 * Real.pi)).mul hcos
  refine hmul.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply]
  ring

lemma abs_bumpDeriv_le (t : ℝ) : |bumpDeriv t| ≤ 30 := by
  unfold bumpDeriv
  have hs : |Real.sin (Real.pi / 2 * (t + 1 / 2))| ≤ 1 := Real.abs_sin_le_one _
  have hc : |Real.cos (Real.pi / 2 * (t + 1 / 2))| ≤ 1 := Real.abs_cos_le_one _
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have h3 : |Real.sin (Real.pi / 2 * (t + 1 / 2))| ^ 3 ≤ 1 := by
    have : |Real.sin (Real.pi / 2 * (t + 1 / 2))| ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hs 3
    simpa using this
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hpi0]
  have hsc : |Real.sin (Real.pi / 2 * (t + 1 / 2))| ^ 3 * |Real.cos (Real.pi / 2 * (t + 1 / 2))| ≤ 1 := by
    nlinarith [abs_nonneg (Real.cos (Real.pi / 2 * (t + 1 / 2)))]
  nlinarith

lemma abs_bumpDeriv2_le (t : ℝ) : |bumpDeriv2 t| ≤ 160 := by
  unfold bumpDeriv2
  have hs : |Real.sin (Real.pi / 2 * (t + 1 / 2))| ≤ 1 := Real.abs_sin_le_one _
  have hc : |Real.cos (Real.pi / 2 * (t + 1 / 2))| ≤ 1 := Real.abs_cos_le_one _
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hs2 : (Real.sin (Real.pi / 2 * (t + 1 / 2))) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hc2 : (Real.cos (Real.pi / 2 * (t + 1 / 2))) ^ 2 ≤ 1 := Real.cos_sq_le_one _
  have hmid : |3 * (Real.cos (Real.pi / 2 * (t + 1 / 2))) ^ 2 -
      (Real.sin (Real.pi / 2 * (t + 1 / 2))) ^ 2| ≤ 3 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (Real.cos (Real.pi / 2 * (t + 1 / 2))),
      sq_nonneg (Real.sin (Real.pi / 2 * (t + 1 / 2)))]
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos (pow_pos hpi0 2), abs_of_nonneg (sq_nonneg _)]
  have hprod : (Real.sin (Real.pi / 2 * (t + 1 / 2))) ^ 2 *
      |3 * (Real.cos (Real.pi / 2 * (t + 1 / 2))) ^ 2 -
        (Real.sin (Real.pi / 2 * (t + 1 / 2))) ^ 2| ≤ 3 := by
    nlinarith [sq_nonneg (Real.sin (Real.pi / 2 * (t + 1 / 2))), abs_nonneg
      (3 * (Real.cos (Real.pi / 2 * (t + 1 / 2))) ^ 2 -
        (Real.sin (Real.pi / 2 * (t + 1 / 2))) ^ 2)]
  nlinarith

/-- Two integrations by parts for a real C^2 function vanishing with its first derivative
    at the endpoints of [a, b], against exp(i * ω * t). -/
lemma norm_ibp2_osc {a b ω M : ℝ} (hab : a ≤ b) (hω : ω ≠ 0) (_hM : 0 ≤ M)
    {f f' f'' : ℝ → ℝ}
    (hf1 : ∀ t ∈ Set.uIcc a b, HasDerivAt f (f' t) t)
    (hf2 : ∀ t ∈ Set.uIcc a b, HasDerivAt f' (f'' t) t)
    (hf''_cont : ContinuousOn f'' (Set.uIcc a b))
    (hfa : f a = 0) (hfb : f b = 0) (hf'a : f' a = 0) (hf'b : f' b = 0)
    (hbd : ∀ t ∈ Set.Icc a b, |f'' t| ≤ M) :
    ‖∫ t in a..b, (f t : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I)‖ ≤
      M * (b - a) / ω ^ 2 := by
  have hIω : ((ω : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) Complex.I_ne_zero
  let E : ℝ → ℂ := fun t => Complex.exp ((ω * t : ℝ) * Complex.I)
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (((ω : ℂ) * Complex.I) * E t) t := by
    intro t
    have hlin : HasDerivAt (fun u : ℝ => ((ω * u : ℝ) : ℂ) * Complex.I) ((ω : ℂ) * Complex.I) t := by
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 := (h1.const_mul (ω : ℂ)).mul_const Complex.I
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_) |>.congr_deriv (by ring)
      push_cast; ring
    have hexp := hlin.cexp
    simpa [E, mul_comm] using hexp
  have hf_cont : ContinuousOn f (Set.uIcc a b) := fun t ht => (hf1 t ht).continuousAt.continuousWithinAt
  have hf'_cont : ContinuousOn f' (Set.uIcc a b) := fun t ht => (hf2 t ht).continuousAt.continuousWithinAt
  have hE_cont : Continuous E := by
    unfold E; fun_prop
  have h1 : (∫ t in a..b, (f t : ℂ) * E t) =
      -((ω : ℂ) * Complex.I)⁻¹ * ∫ t in a..b, (f' t : ℂ) * E t := by
    let F1 : ℝ → ℂ := fun t => (f t : ℂ) * (((ω : ℂ) * Complex.I)⁻¹ * E t)
    have hF1_deriv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt F1 ((f' t : ℂ) * (((ω : ℂ) * Complex.I)⁻¹ * E t) + (f t : ℂ) * E t) t := by
      intro t ht
      have hfc : HasDerivAt (fun u : ℝ => (f u : ℂ)) (f' t : ℂ) t := (hf1 t ht).ofReal_comp
      have hEc : HasDerivAt (fun u : ℝ => ((ω : ℂ) * Complex.I)⁻¹ * E u) (E t) t := by
        have := (hE_deriv t).const_mul ((ω : ℂ) * Complex.I)⁻¹
        refine this.congr_deriv ?_
        rw [← mul_assoc, inv_mul_cancel₀ hIω, one_mul]
      exact hfc.mul hEc
    have hint_fE : IntervalIntegrable (fun t => (f t : ℂ) * E t) volume a b :=
      ((Complex.continuous_ofReal.comp_continuousOn hf_cont).mul hE_cont.continuousOn).intervalIntegrable
    have hint_f'E : IntervalIntegrable (fun t => (f' t : ℂ) * E t) volume a b :=
      ((Complex.continuous_ofReal.comp_continuousOn hf'_cont).mul hE_cont.continuousOn).intervalIntegrable
    have hint_f'E' : IntervalIntegrable (fun t => (f' t : ℂ) * (((ω : ℂ) * Complex.I)⁻¹ * E t)) volume a b := by
      simpa [mul_left_comm, mul_assoc] using hint_f'E.const_mul ((ω : ℂ) * Complex.I)⁻¹
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF1_deriv (hint_f'E'.add hint_fE)
    have hF1a : F1 a = 0 := by simp [F1, hfa]
    have hF1b : F1 b = 0 := by simp [F1, hfb]
    rw [hF1a, hF1b, sub_zero, intervalIntegral.integral_add hint_f'E' hint_fE] at hftc
    have hpull : (∫ t in a..b, (f' t : ℂ) * (((ω : ℂ) * Complex.I)⁻¹ * E t)) =
        ((ω : ℂ) * Complex.I)⁻¹ * ∫ t in a..b, (f' t : ℂ) * E t := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext t; ring
    rw [hpull] at hftc
    linear_combination hftc
  have h2 : (∫ t in a..b, (f' t : ℂ) * E t) =
      -((ω : ℂ) * Complex.I)⁻¹ * ∫ t in a..b, (f'' t : ℂ) * E t := by
    let F2 : ℝ → ℂ := fun t => (f' t : ℂ) * (((ω : ℂ) * Complex.I)⁻¹ * E t)
    have hF2_deriv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt F2 ((f'' t : ℂ) * (((ω : ℂ) * Complex.I)⁻¹ * E t) + (f' t : ℂ) * E t) t := by
      intro t ht
      have hfc : HasDerivAt (fun u : ℝ => (f' u : ℂ)) (f'' t : ℂ) t := (hf2 t ht).ofReal_comp
      have hEc : HasDerivAt (fun u : ℝ => ((ω : ℂ) * Complex.I)⁻¹ * E u) (E t) t := by
        have := (hE_deriv t).const_mul ((ω : ℂ) * Complex.I)⁻¹
        refine this.congr_deriv ?_
        rw [← mul_assoc, inv_mul_cancel₀ hIω, one_mul]
      exact hfc.mul hEc
    have hint_f'E : IntervalIntegrable (fun t => (f' t : ℂ) * E t) volume a b :=
      ((Complex.continuous_ofReal.comp_continuousOn hf'_cont).mul hE_cont.continuousOn).intervalIntegrable
    have hint_f''E : IntervalIntegrable (fun t => (f'' t : ℂ) * E t) volume a b :=
      ((Complex.continuous_ofReal.comp_continuousOn hf''_cont).mul hE_cont.continuousOn).intervalIntegrable
    have hint_f''E' : IntervalIntegrable (fun t => (f'' t : ℂ) * (((ω : ℂ) * Complex.I)⁻¹ * E t)) volume a b := by
      simpa [mul_left_comm, mul_assoc] using hint_f''E.const_mul ((ω : ℂ) * Complex.I)⁻¹
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF2_deriv (hint_f''E'.add hint_f'E)
    have hF2a : F2 a = 0 := by simp [F2, hf'a]
    have hF2b : F2 b = 0 := by simp [F2, hf'b]
    rw [hF2a, hF2b, sub_zero, intervalIntegral.integral_add hint_f''E' hint_f'E] at hftc
    have hpull : (∫ t in a..b, (f'' t : ℂ) * (((ω : ℂ) * Complex.I)⁻¹ * E t)) =
        ((ω : ℂ) * Complex.I)⁻¹ * ∫ t in a..b, (f'' t : ℂ) * E t := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext t; ring
    rw [hpull] at hftc
    linear_combination hftc
  have hcomb : (∫ t in a..b, (f t : ℂ) * E t) =
      (((ω : ℂ) * Complex.I)⁻¹ * ((ω : ℂ) * Complex.I)⁻¹) * ∫ t in a..b, (f'' t : ℂ) * E t := by
    rw [h1, h2]; ring
  rw [hcomb, norm_mul, norm_mul, norm_inv, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
  have hint_norm : ‖∫ t in a..b, (f'' t : ℂ) * E t‖ ≤ M * (b - a) := by
    have hpt : ∀ t ∈ Set.uIoc a b, ‖(f'' t : ℂ) * E t‖ ≤ M := by
      intro t ht
      rw [Set.uIoc_of_le hab] at ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hbd t ⟨ht.1.le, ht.2⟩
    have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at this
  have hinv_sq : ‖ω‖⁻¹ * ‖ω‖⁻¹ = (ω ^ 2)⁻¹ := by
    rw [Real.norm_eq_abs, ← mul_inv, ← sq, sq_abs]
  rw [hinv_sq, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hint_norm (by positivity)

/-! ### Damping and Jacobian factors on t ∈ [-1/2, 3/2] for T ≥ 1 -/

def xScale (T t : ℝ) : ℝ := 1 / (2 * Real.pi * T * Real.exp t)

def yDamp (T t : ℝ) : ℝ := Real.arcsin (xScale T t)

def jacT (T t : ℝ) : ℝ := Real.exp t / Real.sqrt (1 - (xScale T t) ^ 2)

lemma xScale_bounds {T t : ℝ} (hT : 1 ≤ T) (ht1 : -1 / 2 ≤ t) (ht2 : t ≤ 3 / 2) :
    1 / (32 * T) ≤ xScale T t ∧ xScale T t ≤ 1 / (3 * T) := by
  unfold xScale
  have hpi_lo : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have he_lo : (1 / 2 : ℝ) ≤ Real.exp t := by
    have h1 : Real.exp (-1 / 2 : ℝ) ≤ Real.exp t := Real.exp_le_exp.mpr ht1
    have h2 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg,
        le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      have h3 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    linarith
  have he_hi : Real.exp t ≤ 5 := by
    have h1 : Real.exp t ≤ Real.exp (3 / 2 : ℝ) := Real.exp_le_exp.mpr ht2
    have h2 : Real.exp (3 / 2 : ℝ) ≤ 5 := by
      have h3 : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h25 : Real.exp 3 < 25 := by
        rw [he3]
        have := pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 3
        linarith [show (2.72 : ℝ) ^ 3 < 25 by norm_num]
      nlinarith [Real.exp_pos (3 / 2 : ℝ)]
    linarith
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    have h1 : 2 * Real.pi * Real.exp t ≤ 32 := by nlinarith [Real.exp_pos t]
    nlinarith
  · apply one_div_le_one_div_of_le (by positivity)
    have h1 : 3 ≤ 2 * Real.pi * Real.exp t := by nlinarith [Real.exp_pos t]
    nlinarith

lemma yDamp_ge {T t : ℝ} (hT : 1 ≤ T) (ht1 : -1 / 2 ≤ t) (ht2 : t ≤ 3 / 2) :
    1 / (32 * T) ≤ yDamp T t := by
  unfold yDamp
  obtain ⟨hlo, hhi⟩ := xScale_bounds hT ht1 ht2
  have hx0 : 0 ≤ xScale T t := le_trans (by positivity) hlo
  have hx1 : xScale T t ≤ 1 := le_trans hhi (by
    have : 1 / (3 * T) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith)
  have hle : xScale T t ≤ Real.arcsin (xScale T t) := by
    have hsin : Real.sin (Real.arcsin (xScale T t)) ≤ Real.arcsin (xScale T t) :=
      Real.sin_le (Real.arcsin_nonneg.mpr hx0)
    rwa [Real.sin_arcsin (by linarith) hx1] at hsin
  linarith

lemma hasDerivAt_xScale (T t : ℝ) : HasDerivAt (xScale T) (-xScale T t) t := by
  unfold xScale
  have h1 : HasDerivAt (fun u : ℝ => (1 / (2 * Real.pi * T)) * Real.exp (-u))
      ((1 / (2 * Real.pi * T)) * (Real.exp (-t) * (-1))) t :=
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).const_mul _
  refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)).congr_deriv ?_
  · dsimp only; rw [Real.exp_neg]; ring
  · rw [Real.exp_neg]; ring

lemma one_sub_xScale_sq_ge {T t : ℝ} (hT : 1 ≤ T) (ht1 : -1 / 2 ≤ t) (ht2 : t ≤ 3 / 2) :
    8 / 9 ≤ 1 - (xScale T t) ^ 2 := by
  obtain ⟨hlo, hhi⟩ := xScale_bounds hT ht1 ht2
  have hhi1 : xScale T t ≤ 1 / 3 := le_trans hhi (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hx0 : 0 ≤ xScale T t := le_trans (by positivity) hlo
  nlinarith

lemma hasDerivAt_yDamp {T t : ℝ} (hT : 1 ≤ T) (ht1 : -1 / 2 ≤ t) (ht2 : t ≤ 3 / 2) :
    HasDerivAt (yDamp T) (-xScale T t / Real.sqrt (1 - (xScale T t) ^ 2)) t := by
  unfold yDamp
  have h89 := one_sub_xScale_sq_ge hT ht1 ht2
  have hsq : 1 - (xScale T t) ^ 2 ≠ 0 := by linarith
  have h := (Real.hasDerivAt_arcsin (by
    intro heq; rw [heq] at h89; norm_num at h89) (by
    intro heq; rw [heq] at h89; norm_num at h89)).comp t (hasDerivAt_xScale T t)
  refine h.congr_deriv ?_
  ring

lemma hasDerivAt_yDamp_deriv {T t : ℝ} (hT : 1 ≤ T) (ht1 : -1 / 2 ≤ t) (ht2 : t ≤ 3 / 2) :
    HasDerivAt (fun u => -xScale T u / Real.sqrt (1 - (xScale T u) ^ 2))
      (xScale T t / (Real.sqrt (1 - (xScale T t) ^ 2)) ^ 3) t := by
  have h89 := one_sub_xScale_sq_ge hT ht1 ht2
  have hpos : 0 < 1 - (xScale T t) ^ 2 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - (xScale T t) ^ 2) := Real.sqrt_pos.mpr hpos
  have hx := hasDerivAt_xScale T t
  have h1mx2 : HasDerivAt (fun u => 1 - (xScale T u) ^ 2) (2 * (xScale T t) ^ 2) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).sub (hx.pow 2)
    refine h.congr_deriv ?_; ring
  have hsq := (Real.hasDerivAt_sqrt hpos.ne').comp t h1mx2
  have hdiv := hx.neg.div hsq hsqrt_pos.ne'
  refine hdiv.congr_deriv ?_
  have hsq2 : Real.sqrt (1 - (xScale T t) ^ 2) ^ 2 = 1 - (xScale T t) ^ 2 := Real.sq_sqrt hpos.le
  simp only [Function.comp_apply, Pi.neg_apply]
  field_simp [hsqrt_pos.ne']
  rw [hsq2]
  ring

lemma hasDerivAt_jacT {T t : ℝ} (hT : 1 ≤ T) (ht1 : -1 / 2 ≤ t) (ht2 : t ≤ 3 / 2) :
    HasDerivAt (jacT T)
      (Real.exp t * (1 - 2 * (xScale T t) ^ 2) / (Real.sqrt (1 - (xScale T t) ^ 2)) ^ 3) t := by
  unfold jacT
  have h89 := one_sub_xScale_sq_ge hT ht1 ht2
  have hpos : 0 < 1 - (xScale T t) ^ 2 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - (xScale T t) ^ 2) := Real.sqrt_pos.mpr hpos
  have hx := hasDerivAt_xScale T t
  have h1mx2 : HasDerivAt (fun u => 1 - (xScale T u) ^ 2) (2 * (xScale T t) ^ 2) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).sub (hx.pow 2)
    refine h.congr_deriv ?_; ring
  have hsq := (Real.hasDerivAt_sqrt hpos.ne').comp t h1mx2
  have hdiv := (Real.hasDerivAt_exp t).div hsq hsqrt_pos.ne'
  refine hdiv.congr_deriv ?_
  have hsq2 : Real.sqrt (1 - (xScale T t) ^ 2) ^ 2 = 1 - (xScale T t) ^ 2 := Real.sq_sqrt hpos.le
  simp only [Function.comp_apply]
  field_simp [hsqrt_pos.ne']
  rw [hsq2]
  ring

lemma hasDerivAt_jacT_deriv {T t : ℝ} (hT : 1 ≤ T) (ht1 : -1 / 2 ≤ t) (ht2 : t ≤ 3 / 2) :
    HasDerivAt (fun u => Real.exp u * (1 - 2 * (xScale T u) ^ 2) / (Real.sqrt (1 - (xScale T u) ^ 2)) ^ 3)
      (Real.exp t * (1 - 2 * (xScale T t) ^ 2 + 4 * (xScale T t) ^ 4) /
        (Real.sqrt (1 - (xScale T t) ^ 2)) ^ 5) t := by
  have h89 := one_sub_xScale_sq_ge hT ht1 ht2
  have hpos : 0 < 1 - (xScale T t) ^ 2 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - (xScale T t) ^ 2) := Real.sqrt_pos.mpr hpos
  have hx := hasDerivAt_xScale T t
  have h1mx2 : HasDerivAt (fun u => 1 - (xScale T u) ^ 2) (2 * (xScale T t) ^ 2) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).sub (hx.pow 2)
    refine h.congr_deriv ?_; ring
  have hsq := (Real.hasDerivAt_sqrt hpos.ne').comp t h1mx2
  have hnum : HasDerivAt (fun u => Real.exp u * (1 - 2 * (xScale T u) ^ 2))
      (Real.exp t * (1 - 2 * (xScale T t) ^ 2) + Real.exp t * (4 * (xScale T t) ^ 2)) t := by
    have h2 := (hasDerivAt_const t (1 : ℝ)).sub ((hx.pow 2).const_mul 2)
    have hm := (Real.hasDerivAt_exp t).mul h2
    refine hm.congr_deriv ?_; simp only [Pi.sub_apply, Pi.pow_apply]; ring
  have hden := hsq.pow 3
  have hdiv := hnum.div hden (pow_ne_zero 3 hsqrt_pos.ne')
  refine hdiv.congr_deriv ?_
  have hsq2 : Real.sqrt (1 - (xScale T t) ^ 2) ^ 2 = 1 - (xScale T t) ^ 2 := Real.sq_sqrt hpos.le
  simp only [Pi.pow_apply, Function.comp_apply]
  field_simp [hsqrt_pos.ne']
  have hpow5 : Real.sqrt (1 - xScale T t ^ 2) ^ 5 =
      (Real.sqrt (1 - xScale T t ^ 2) ^ 2) ^ 2 * Real.sqrt (1 - xScale T t ^ 2) := by ring
  have hpow4 : Real.sqrt (1 - xScale T t ^ 2) ^ 4 = (Real.sqrt (1 - xScale T t ^ 2) ^ 2) ^ 2 := by ring
  have hpow3 : Real.sqrt (1 - xScale T t ^ 2) ^ 3 =
      Real.sqrt (1 - xScale T t ^ 2) ^ 2 * Real.sqrt (1 - xScale T t ^ 2) := by ring
  norm_num only; rw [hpow4, hsq2]; ring


private lemma poly_exp_absorb {u : ℝ} (hu : 0 ≤ u) :
    (1640 + 232 * u + 6 * u ^ 2) * Real.exp (-u / 64) ≤ 2000000 := by
  have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ u / 64 by positivity) 3
  have h3 : (∑ i ∈ Finset.range 3, (u / 64) ^ i / (i.factorial : ℝ)) =
      1 + u / 64 + (u / 64) ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one]; ring
  rw [h3] at hsum
  have hpoly : 1640 + 232 * u + 6 * u ^ 2 ≤ 2000000 * (1 + u / 64 + (u / 64) ^ 2 / 2) := by
    nlinarith
  have hle : 1640 + 232 * u + 6 * u ^ 2 ≤ 2000000 * Real.exp (u / 64) := by linarith
  rw [show -u / 64 = -(u / 64) by ring, Real.exp_neg]
  have hmul := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (Real.exp_pos (u / 64)).le)
  have hcancel : 2000000 * Real.exp (u / 64) * (Real.exp (u / 64))⁻¹ = 2000000 := by
    rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  linarith

set_option maxHeartbeats 800000 in
/-- Main oscillatory integral bound for the dyadic change-of-variables kernel. -/
theorem norm_osc_kernel_le {T a b : ℝ} (hT : 1 ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖∫ t in (-1 / 2 : ℝ)..(3 / 2 : ℝ),
      ((bump t * jacT T t * Real.exp (-(a + b) * yDamp T t) : ℝ) : ℂ) *
        Complex.exp (((a - b) * t : ℝ) * Complex.I)‖ ≤
      10000000 * Real.exp (-(a + b) / (64 * T)) / (1 + (a - b) ^ 2) := by
  set lam : ℝ := a + b
  have hlam : 0 ≤ lam := add_nonneg ha hb
  have hTpos : 0 < T := by linarith
  have hab_le : (-1 / 2 : ℝ) ≤ (3 / 2 : ℝ) := by norm_num
  -- Pointwise bounds on [-1/2, 3/2]
  have hsqrt_lo : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2 : ℝ), 9 / 10 ≤ Real.sqrt (1 - (xScale T t) ^ 2) := by
    intro t ht
    have h89 := one_sub_xScale_sq_ge hT ht.1 ht.2
    have h1 : (9 / 10 : ℝ) ^ 2 ≤ 1 - (xScale T t) ^ 2 := by linarith [show (9 / 10 : ℝ) ^ 2 ≤ 8 / 9 by norm_num]
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)] using Real.sqrt_le_sqrt h1
  have hexp_t_le : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2 : ℝ), Real.exp t ≤ 5 := by
    intro t ht
    have h1 : Real.exp t ≤ Real.exp (3 / 2 : ℝ) := Real.exp_le_exp.mpr ht.2
    have h3 : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h25 : Real.exp 3 < 25 := by
      rw [he3]
      have := pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 3
      linarith [show (2.72 : ℝ) ^ 3 < 25 by norm_num]
    have hle5 : Real.exp (3 / 2 : ℝ) ≤ 5 := by nlinarith [Real.exp_pos (3 / 2 : ℝ)]
    linarith
  have hexp_damp : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2 : ℝ),
      Real.exp (-lam * yDamp T t) ≤ Real.exp (-lam / (32 * T)) := by
    intro t ht
    apply Real.exp_le_exp.mpr
    have hy := yDamp_ge hT ht.1 ht.2
    have h1 : lam * (1 / (32 * T)) ≤ lam * yDamp T t := mul_le_mul_of_nonneg_left hy hlam
    linarith [show -lam / (32 * T) = -(lam * (1 / (32 * T))) by ring]
  -- Case 1: |a - b| <= 1 (direct triangle inequality)
  by_cases hsmall : |a - b| ≤ 1
  · have hpt : ∀ t ∈ Set.uIoc (-1 / 2 : ℝ) (3 / 2 : ℝ),
        ‖((bump t * jacT T t * Real.exp (-lam * yDamp T t) : ℝ) : ℂ) *
          Complex.exp (((a - b) * t : ℝ) * Complex.I)‖ ≤
          24 * Real.exp (-lam / (32 * T)) := by
      intro t ht
      rw [Set.uIoc_of_le hab_le] at ht
      have hmem : t ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2 : ℝ) := ⟨ht.1.le, ht.2⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hb0 := bump_nonneg t
      have hb4 := bump_le_four t
      have hsq := hsqrt_lo t hmem
      have het := hexp_t_le t hmem
      have hj0 : 0 ≤ jacT T t := div_nonneg (Real.exp_pos t).le (by linarith)
      have hj6 : jacT T t ≤ 6 := by
        unfold jacT
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hed := hexp_damp t hmem
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hb0 hj0) (Real.exp_pos _).le)]
      have h1 : bump t * jacT T t ≤ 24 := by nlinarith
      exact mul_le_mul h1 hed (Real.exp_pos _).le (by norm_num)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2 - -1 / 2)] at hint
    have hden : 1 + (a - b) ^ 2 ≤ 2 := by
      have : (a - b) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (a - b)]
      linarith
    have hexp_cmp : Real.exp (-lam / (32 * T)) ≤ Real.exp (-lam / (64 * T)) :=
      Real.exp_le_exp.mpr (by
        have : 0 ≤ lam / (64 * T) := by positivity
        linarith [show -lam / (32 * T) = -2 * (lam / (64 * T)) by ring,
          show -lam / (64 * T) = -(lam / (64 * T)) by ring])
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.exp_pos (-lam / (64 * T))]
  -- Case 2: |a - b| > 1 (two integrations by parts)
  · push Not at hsmall
    have hω_ne : a - b ≠ 0 := fun h => by rw [h, abs_zero] at hsmall; linarith
    let J' : ℝ → ℝ := fun t => Real.exp t * (1 - 2 * (xScale T t) ^ 2) / (Real.sqrt (1 - (xScale T t) ^ 2)) ^ 3
    let J'' : ℝ → ℝ := fun t => Real.exp t * (1 - 2 * (xScale T t) ^ 2 + 4 * (xScale T t) ^ 4) / (Real.sqrt (1 - (xScale T t) ^ 2)) ^ 5
    let y' : ℝ → ℝ := fun t => -xScale T t / Real.sqrt (1 - (xScale T t) ^ 2)
    let y'' : ℝ → ℝ := fun t => xScale T t / (Real.sqrt (1 - (xScale T t) ^ 2)) ^ 3
    let G : ℝ → ℝ := fun t => bump t * jacT T t
    let G' : ℝ → ℝ := fun t => bumpDeriv t * jacT T t + bump t * J' t
    let G'' : ℝ → ℝ := fun t => bumpDeriv2 t * jacT T t + 2 * bumpDeriv t * J' t + bump t * J'' t
    let f : ℝ → ℝ := fun t => G t * Real.exp (-lam * yDamp T t)
    let f' : ℝ → ℝ := fun t => (G' t - lam * G t * y' t) * Real.exp (-lam * yDamp T t)
    let f'' : ℝ → ℝ := fun t =>
      (G'' t - 2 * lam * G' t * y' t + lam ^ 2 * G t * (y' t) ^ 2 - lam * G t * y'' t) *
        Real.exp (-lam * yDamp T t)
    have hf1 : ∀ t ∈ Set.uIcc (-1 / 2 : ℝ) (3 / 2 : ℝ), HasDerivAt f (f' t) t := by
      intro t ht
      rw [Set.uIcc_of_le hab_le] at ht
      have hG : HasDerivAt G (G' t) t := (hasDerivAt_bump t).mul (hasDerivAt_jacT hT ht.1 ht.2)
      have hE : HasDerivAt (fun u => Real.exp (-lam * yDamp T u))
          (Real.exp (-lam * yDamp T t) * (-lam * y' t)) t := by
        have := ((hasDerivAt_yDamp hT ht.1 ht.2).const_mul (-lam)).exp
        simpa [y', mul_comm] using this
      have hm := hG.mul hE
      refine hm.congr_deriv ?_; dsimp [f']; ring
    have hf2 : ∀ t ∈ Set.uIcc (-1 / 2 : ℝ) (3 / 2 : ℝ), HasDerivAt f' (f'' t) t := by
      intro t ht
      rw [Set.uIcc_of_le hab_le] at ht
      have hG : HasDerivAt G (G' t) t := (hasDerivAt_bump t).mul (hasDerivAt_jacT hT ht.1 ht.2)
      have hG' : HasDerivAt G' (G'' t) t := by
        have h1 := (hasDerivAt_bumpDeriv t).mul (hasDerivAt_jacT hT ht.1 ht.2)
        have h2 := (hasDerivAt_bump t).mul (hasDerivAt_jacT_deriv hT ht.1 ht.2)
        exact (h1.add h2).congr_deriv (by dsimp [G'', J', J'']; ring)
      have hy' : HasDerivAt y' (y'' t) t := hasDerivAt_yDamp_deriv hT ht.1 ht.2
      have hpre : HasDerivAt (fun u => G' u - lam * G u * y' u)
          (G'' t - lam * G' t * y' t - lam * G t * y'' t) t := by
        have h1 := ((hG.const_mul lam).mul hy')
        exact (hG'.sub h1).congr_deriv (by ring)
      have hE : HasDerivAt (fun u => Real.exp (-lam * yDamp T u))
          (Real.exp (-lam * yDamp T t) * (-lam * y' t)) t := by
        have := ((hasDerivAt_yDamp hT ht.1 ht.2).const_mul (-lam)).exp
        simpa [y', mul_comm] using this
      have hm := hpre.mul hE
      refine hm.congr_deriv ?_; dsimp [f'']; ring
    have hf''_cont : ContinuousOn f'' (Set.uIcc (-1 / 2 : ℝ) (3 / 2 : ℝ)) := by
      intro t ht
      rw [Set.uIcc_of_le hab_le] at ht
      have hsq_pos : 0 < Real.sqrt (1 - (xScale T t) ^ 2) := by linarith [hsqrt_lo t ht]
      have h1 : ContinuousAt (xScale T) t := (hasDerivAt_xScale T t).continuousAt
      have h2 : ContinuousAt (yDamp T) t := (hasDerivAt_yDamp hT ht.1 ht.2).continuousAt
      have h3 : ContinuousAt (jacT T) t := (hasDerivAt_jacT hT ht.1 ht.2).continuousAt
      have h4 : ContinuousAt J' t := (hasDerivAt_jacT_deriv hT ht.1 ht.2).continuousAt
      have h5 : ContinuousAt y' t := (hasDerivAt_yDamp_deriv hT ht.1 ht.2).continuousAt
      have hsq_c : ContinuousAt (fun u => Real.sqrt (1 - (xScale T u) ^ 2)) t := by
        have : ContinuousAt (fun u => 1 - (xScale T u) ^ 2) t :=
          continuousAt_const.sub (h1.pow 2)
        exact Real.continuous_sqrt.continuousAt.comp this
      have hJ''_c : ContinuousAt J'' t := by
        dsimp [J'']
        refine ((Real.continuous_exp.continuousAt.mul
          ((continuousAt_const.sub ((h1.pow 2).const_mul 2)).add ((h1.pow 4).const_mul 4))).div
          (hsq_c.pow 5) (pow_ne_zero 5 hsq_pos.ne'))
      have hy''_c : ContinuousAt y'' t := by
        dsimp [y'']
        exact h1.div (hsq_c.pow 3) (pow_ne_zero 3 hsq_pos.ne')
      have hb_c : ContinuousAt bump t := (hasDerivAt_bump t).continuousAt
      have hb'_c : ContinuousAt bumpDeriv t := (hasDerivAt_bumpDeriv t).continuousAt
      have hb''_c : ContinuousAt bumpDeriv2 t := by unfold bumpDeriv2; fun_prop
      have hG_c : ContinuousAt G t := hb_c.mul h3
      have hG'_c : ContinuousAt G' t := (hb'_c.mul h3).add (hb_c.mul h4)
      have hG''_c : ContinuousAt G'' t := ((hb''_c.mul h3).add ((hb'_c.const_mul 2).mul h4)).add (hb_c.mul hJ''_c)
      have hE_c : ContinuousAt (fun u => Real.exp (-lam * yDamp T u)) t :=
        Real.continuous_exp.continuousAt.comp (continuousAt_const.mul h2)
      dsimp [f'']
      exact ((((hG''_c.sub (((hG'_c.const_mul (2 * lam)).mul h5))).add
        ((hG_c.const_mul (lam ^ 2)).mul (h5.pow 2))).sub
        ((hG_c.const_mul lam).mul hy''_c)).mul hE_c).continuousWithinAt
    have hfa : f (-1 / 2) = 0 := by simp [f, G, bump_left]
    have hfb : f (3 / 2) = 0 := by simp [f, G, bump_right]
    have hf'a : f' (-1 / 2) = 0 := by simp [f', G', G, bump_left, bumpDeriv_left]
    have hf'b : f' (3 / 2) = 0 := by simp [f', G', G, bump_right, bumpDeriv_right]
    -- Bound |f'' t| <= 2000000 * exp(-lam / (64 * T))
    have hbd : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2 : ℝ),
        |f'' t| ≤ 2000000 * Real.exp (-lam / (64 * T)) := by
      intro t ht
      obtain ⟨hxlo, hxhi⟩ := xScale_bounds hT ht.1 ht.2
      have hx0 : 0 ≤ xScale T t := le_trans (by positivity) hxlo
      have hx13 : xScale T t ≤ 1 / 3 := le_trans hxhi (one_div_le_one_div_of_le (by norm_num) (by linarith))
      have hsq := hsqrt_lo t ht
      have het := hexp_t_le t ht
      have hJ_le : |jacT T t| ≤ 6 := by
        unfold jacT
        rw [abs_of_nonneg (div_nonneg (Real.exp_pos t).le (by linarith)), div_le_iff₀ (by linarith)]
        linarith
      have hsq_pos : 0 < Real.sqrt (1 - (xScale T t) ^ 2) := by linarith
      have hJ'_le : |J' t| ≤ 10 := by
        dsimp [J']
        rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos t), abs_of_pos (pow_pos hsq_pos 3),
          div_le_iff₀ (pow_pos hsq_pos 3)]
        have h1 : |1 - 2 * (xScale T t) ^ 2| ≤ 1 := by
          rw [abs_le]; constructor <;> nlinarith
        have h2 : (7 / 10 : ℝ) ≤ (Real.sqrt (1 - (xScale T t) ^ 2)) ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 10) hsq 3
          linarith [show (7 / 10 : ℝ) ≤ (9 / 10 : ℝ) ^ 3 by norm_num]
        nlinarith [Real.exp_pos t]
      have hJ''_le : |J'' t| ≤ 20 := by
        dsimp [J'']
        rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos t), abs_of_pos (pow_pos hsq_pos 5),
          div_le_iff₀ (pow_pos hsq_pos 5)]
        have h1 : |1 - 2 * (xScale T t) ^ 2 + 4 * (xScale T t) ^ 4| ≤ 2 := by
          have hx2 : (xScale T t) ^ 2 ≤ 1 / 9 := by nlinarith
          have hx4 : (xScale T t) ^ 4 ≤ 1 / 9 := by
            have : (xScale T t) ^ 4 = ((xScale T t) ^ 2) ^ 2 := by ring
            rw [this]; nlinarith
          have hx2_nn : 0 ≤ (xScale T t) ^ 2 := sq_nonneg _
          have hx4_nn : 0 ≤ (xScale T t) ^ 4 := by positivity
          rw [abs_le]; constructor <;> linarith
        have h2 : (1 / 2 : ℝ) ≤ (Real.sqrt (1 - (xScale T t) ^ 2)) ^ 5 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 10) hsq 5
          linarith [show (1 / 2 : ℝ) ≤ (9 / 10 : ℝ) ^ 5 by norm_num]
        have hprod : Real.exp t * |1 - 2 * (xScale T t) ^ 2 + 4 * (xScale T t) ^ 4| ≤ 10 := by
          have := mul_le_mul het h1 (abs_nonneg _) (by norm_num)
          linarith
        linarith
      have hy'_le : |y' t| ≤ 1 / (2 * T) := by
        dsimp [y']
        rw [abs_div, abs_neg, abs_of_nonneg hx0, abs_of_pos (by linarith : 0 < Real.sqrt (1 - (xScale T t) ^ 2)),
          div_le_div_iff₀ (by linarith) (by positivity)]
        nlinarith [show xScale T t * (2 * T) ≤ 2 / 3 by
          have := mul_le_mul_of_nonneg_right hxhi (by positivity : 0 ≤ 2 * T)
          have h2 : 1 / (3 * T) * (2 * T) = 2 / 3 := by field_simp [hTpos.ne']
          linarith]
      have hy''_le : |y'' t| ≤ 1 / (2 * T) := by
        dsimp [y'']
        rw [abs_div, abs_of_nonneg hx0, abs_of_pos (pow_pos (by linarith) 3),
          div_le_div_iff₀ (pow_pos (by linarith) 3) (by positivity)]
        have h2 : (7 / 10 : ℝ) ≤ (Real.sqrt (1 - (xScale T t) ^ 2)) ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 10) hsq 3
          linarith [show (7 / 10 : ℝ) ≤ (9 / 10 : ℝ) ^ 3 by norm_num]
        have hx2T : xScale T t * (2 * T) ≤ 2 / 3 := by
          have := mul_le_mul_of_nonneg_right hxhi (by positivity : 0 ≤ 2 * T)
          have h3 : 1 / (3 * T) * (2 * T) = 2 / 3 := by field_simp [hTpos.ne']
          linarith
        nlinarith
      have hG_le : |G t| ≤ 24 := by
        dsimp [G]; rw [abs_mul, abs_of_nonneg (bump_nonneg t)]
        have := mul_le_mul (bump_le_four t) hJ_le (abs_nonneg _) (by norm_num)
        linarith
      have hG'_le : |G' t| ≤ 220 := by
        dsimp [G']
        calc |bumpDeriv t * jacT T t + bump t * J' t|
            ≤ |bumpDeriv t| * |jacT T t| + |bump t| * |J' t| := by
              simpa only [abs_mul] using abs_add_le (bumpDeriv t * jacT T t) (bump t * J' t)
          _ ≤ 30 * 6 + 4 * 10 := by
              rw [abs_of_nonneg (bump_nonneg t)]
              exact add_le_add (mul_le_mul (abs_bumpDeriv_le t) hJ_le (abs_nonneg _) (by norm_num))
                (mul_le_mul (bump_le_four t) hJ'_le (abs_nonneg _) (by norm_num))
          _ = 220 := by norm_num
      have hG''_le : |G'' t| ≤ 1640 := by
        dsimp [G'']
        have h1 : |bumpDeriv2 t * jacT T t + 2 * bumpDeriv t * J' t + bump t * J'' t| ≤
            |bumpDeriv2 t| * |jacT T t| + 2 * |bumpDeriv t| * |J' t| + |bump t| * |J'' t| := by
          have ha1 := abs_add_le (bumpDeriv2 t * jacT T t + 2 * bumpDeriv t * J' t) (bump t * J'' t)
          have ha2 := abs_add_le (bumpDeriv2 t * jacT T t) (2 * bumpDeriv t * J' t)
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha1 ha2
          linarith
        rw [abs_of_nonneg (bump_nonneg t)] at h1
        have hp1 := mul_le_mul (abs_bumpDeriv2_le t) hJ_le (abs_nonneg _) (by norm_num)
        have hp2 := mul_le_mul (abs_bumpDeriv_le t) hJ'_le (abs_nonneg _) (by norm_num)
        have hp3 := mul_le_mul (bump_le_four t) hJ''_le (abs_nonneg _) (by norm_num)
        linarith
      set u : ℝ := lam / T
      have hu : 0 ≤ u := by positivity
      have hpre_le : |G'' t - 2 * lam * G' t * y' t + lam ^ 2 * G t * (y' t) ^ 2 - lam * G t * y'' t| ≤
          1640 + 232 * u + 6 * u ^ 2 := by
        have htri : |G'' t - 2 * lam * G' t * y' t + lam ^ 2 * G t * (y' t) ^ 2 - lam * G t * y'' t| ≤
            |G'' t| + 2 * lam * |G' t| * |y' t| + lam ^ 2 * |G t| * |y' t| ^ 2 + lam * |G t| * |y'' t| := by
          have t1 := abs_sub (G'' t - 2 * lam * G' t * y' t + lam ^ 2 * G t * (y' t) ^ 2) (lam * G t * y'' t)
          have t2 := abs_add_le (G'' t - 2 * lam * G' t * y' t) (lam ^ 2 * G t * (y' t) ^ 2)
          have t3 := abs_sub (G'' t) (2 * lam * G' t * y' t)
          simp only [abs_mul, abs_pow, abs_of_nonneg hlam, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t1 t2 t3
          linarith
        have hb2 : 2 * lam * |G' t| * |y' t| ≤ 220 * u := by
          have : |G' t| * |y' t| ≤ 220 * (1 / (2 * T)) :=
            mul_le_mul hG'_le hy'_le (abs_nonneg _) (by norm_num)
          have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 2 * lam)
          have hrew : 2 * lam * (220 * (1 / (2 * T))) = 220 * u := by dsimp [u]; field_simp [hTpos.ne']
          linarith
        have hb3 : lam ^ 2 * |G t| * |y' t| ^ 2 ≤ 6 * u ^ 2 := by
          have hysq : |y' t| ^ 2 ≤ (1 / (2 * T)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy'_le 2
          have : |G t| * |y' t| ^ 2 ≤ 24 * (1 / (2 * T)) ^ 2 :=
            mul_le_mul hG_le hysq (sq_nonneg _) (by norm_num)
          have := mul_le_mul_of_nonneg_left this (sq_nonneg lam)
          have hrew : lam ^ 2 * (24 * (1 / (2 * T)) ^ 2) = 6 * u ^ 2 := by dsimp [u]; field_simp [hTpos.ne']; ring
          linarith
        have hb4 : lam * |G t| * |y'' t| ≤ 12 * u := by
          have : |G t| * |y'' t| ≤ 24 * (1 / (2 * T)) :=
            mul_le_mul hG_le hy''_le (abs_nonneg _) (by norm_num)
          have := mul_le_mul_of_nonneg_left this hlam
          have hrew : lam * (24 * (1 / (2 * T))) = 12 * u := by dsimp [u]; field_simp [hTpos.ne']; ring
          linarith
        linarith
      have hexp_poly := poly_exp_absorb hu
      dsimp [f'']
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hed := hexp_damp t ht
      have hsplit : Real.exp (-lam / (32 * T)) = Real.exp (-u / 64) * Real.exp (-lam / (64 * T)) := by
        rw [← Real.exp_add]; congr 1; dsimp [u]; ring
      calc |G'' t - 2 * lam * G' t * y' t + lam ^ 2 * G t * (y' t) ^ 2 - lam * G t * y'' t| *
            Real.exp (-lam * yDamp T t)
          ≤ (1640 + 232 * u + 6 * u ^ 2) * Real.exp (-lam / (32 * T)) :=
            mul_le_mul hpre_le hed (Real.exp_pos _).le (by positivity)
        _ = ((1640 + 232 * u + 6 * u ^ 2) * Real.exp (-u / 64)) * Real.exp (-lam / (64 * T)) := by
            rw [hsplit]; ring
        _ ≤ 2000000 * Real.exp (-lam / (64 * T)) :=
            mul_le_mul_of_nonneg_right hexp_poly (Real.exp_pos _).le
    have hibp := norm_ibp2_osc hab_le hω_ne (by positivity) hf1 hf2 hf''_cont hfa hfb hf'a hf'b hbd
    have hden : 1 + (a - b) ^ 2 ≤ 2 * (a - b) ^ 2 := by
      have : 1 ≤ (a - b) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (a - b)]
      linarith
    have hfin : 2000000 * Real.exp (-lam / (64 * T)) * (3 / 2 - -1 / 2) / (a - b) ^ 2 ≤
        10000000 * Real.exp (-lam / (64 * T)) / (1 + (a - b) ^ 2) := by
      rw [div_le_div_iff₀ (sq_pos_of_ne_zero hω_ne) (by positivity)]
      nlinarith [Real.exp_pos (-lam / (64 * T)), sq_pos_of_ne_zero hω_ne]
    exact hibp.trans hfin

end

end KcDeviation
