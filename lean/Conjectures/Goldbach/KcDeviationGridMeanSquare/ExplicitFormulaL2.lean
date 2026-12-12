import Mathlib
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.KcDeviationGridMeanSquare.OscillatoryKernel
import Conjectures.Goldbach.KcDeviationGridMeanSquare.SobolevAndMoment

namespace KcDeviation

open Real Complex MeasureTheory Set Finset Filter ArithmeticFunction DirichletCharacter
open GoldbachDensity GoldbachDensityCircle GoldbachDensityProgression
open scoped Topology Interval

noncomputable section

/-- The point `w(u) = N⁻¹ - 2π i u` on the vertical line `Re(z) = 1/N`. -/
def wLine (N u : ℝ) : ℂ := ((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * I

lemma wLine_re (N u : ℝ) : (wLine N u).re = N⁻¹ := by
  simp [wLine, Complex.sub_re, Complex.mul_re]

lemma wLine_im (N u : ℝ) : (wLine N u).im = -2 * Real.pi * u := by
  simp [wLine, Complex.sub_im, Complex.mul_im]

/-- The reparameterization `u(t) = U e^t √(1 - xScale(T, t)^2)` with `T = N U`. -/
def uParam (N U t : ℝ) : ℝ :=
  U * Real.exp t * Real.sqrt (1 - (xScale (N * U) t) ^ 2)

lemma uParam_deriv {N U t : ℝ} (hN : 0 < N) (hU : 0 < U) (hT : 1 ≤ N * U)
    (ht1 : -1 / 2 ≤ t) (ht2 : t ≤ 3 / 2) :
    HasDerivAt (uParam N U) (U * jacT (N * U) t) t := by
  have hx_bd := xScale_bounds hT ht1 ht2
  have h1mx_pos : 0 < 1 - (xScale (N * U) t) ^ 2 := by
    have := one_sub_xScale_sq_ge hT ht1 ht2
    linarith
  have hx_deriv := hasDerivAt_xScale (N * U) t
  have hsq_deriv : HasDerivAt (fun s => 1 - (xScale (N * U) s) ^ 2)
      (2 * (xScale (N * U) t) ^ 2) t := by
    have h1 := (hasDerivAt_const t (1 : ℝ)).sub (hx_deriv.pow 2)
    refine h1.congr_deriv ?_
    ring
  have hsqrt_deriv : HasDerivAt (fun s => Real.sqrt (1 - (xScale (N * U) s) ^ 2))
      ((xScale (N * U) t) ^ 2 / Real.sqrt (1 - (xScale (N * U) t) ^ 2)) t := by
    have h1 := hsq_deriv.sqrt h1mx_pos.ne'
    refine h1.congr_deriv ?_
    have hsr : Real.sqrt (1 - (xScale (N * U) t) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1mx_pos).ne'
    field_simp [hsr]
  have hprod := ((Real.hasDerivAt_exp t).const_mul U).mul hsqrt_deriv
  refine hprod.congr_deriv ?_
  unfold jacT
  have hsr : Real.sqrt (1 - (xScale (N * U) t) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1mx_pos).ne'
  have hsq_eq : Real.sqrt (1 - (xScale (N * U) t) ^ 2) ^ 2 = 1 - (xScale (N * U) t) ^ 2 := Real.sq_sqrt h1mx_pos.le
  have heq : U * Real.exp t * Real.sqrt (1 - (xScale (N * U) t) ^ 2) +
      U * Real.exp t * ((xScale (N * U) t) ^ 2 / Real.sqrt (1 - (xScale (N * U) t) ^ 2)) =
      U * Real.exp t * (Real.sqrt (1 - (xScale (N * U) t) ^ 2) ^ 2 + (xScale (N * U) t) ^ 2) /
        Real.sqrt (1 - (xScale (N * U) t) ^ 2) := by field_simp [hsr]
  rw [heq, hsq_eq]
  ring

/-- Exact polar formula for `wLine N (uParam N U t)`. -/
lemma wLine_uParam_eq {N U t : ℝ} (hN : 0 < N) (hU : 0 < U) (hT : 1 ≤ N * U)
    (ht1 : -1 / 2 ≤ t) (ht2 : t ≤ 3 / 2) :
    wLine N (uParam N U t) =
      Complex.exp (((Real.log (2 * Real.pi * U * Real.exp t) : ℝ) : ℂ) +
        ((-(Real.pi / 2 - yDamp (N * U) t) : ℝ) : ℂ) * I) := by
  have hr_pos : 0 < 2 * Real.pi * U * Real.exp t := by positivity
  have hx_bd := xScale_bounds hT ht1 ht2
  have hx_le1 : xScale (N * U) t ≤ 1 := by
    have h1 : 1 / (3 * (N * U)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith [hx_bd.2]
  have hx_ge_neg1 : -1 ≤ xScale (N * U) t := by
    have h1 : 0 < 1 / (32 * (N * U)) := by positivity
    linarith [hx_bd.1]
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr_pos, Complex.exp_mul_I]
  apply Complex.ext
  · rw [wLine_re]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.cos_ofReal_re, Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, sub_zero, mul_zero, mul_one, add_zero]
    rw [Real.cos_neg, Real.cos_pi_div_two_sub, yDamp, Real.sin_arcsin hx_ge_neg1 hx_le1]
    unfold xScale
    field_simp [hN.ne', hU.ne', Real.pi_pos.ne', (Real.exp_pos t).ne']
  · rw [wLine_im]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.cos_ofReal_im, Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, add_zero, mul_zero, mul_one, sub_zero]
    rw [Real.sin_neg, Real.sin_pi_div_two_sub, yDamp, Real.cos_arcsin]
    unfold uParam
    ring

lemma wLine_uParam_log {N U t : ℝ} (hN : 0 < N) (hU : 0 < U) (hT : 1 ≤ N * U)
    (ht1 : -1 / 2 ≤ t) (ht2 : t ≤ 3 / 2) :
    Complex.log (wLine N (uParam N U t)) =
      ((Real.log (2 * Real.pi * U * Real.exp t) : ℝ) : ℂ) +
        ((-(Real.pi / 2 - yDamp (N * U) t) : ℝ) : ℂ) * I := by
  rw [wLine_uParam_eq hN hU hT ht1 ht2]
  have hy_nn : 0 ≤ yDamp (N * U) t := by
    have := yDamp_ge hT ht1 ht2
    have hTpos : 0 < N * U := by linarith
    linarith [show (0 : ℝ) < 1 / (32 * (N * U)) by positivity]
  have hy_le : yDamp (N * U) t ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  apply Complex.log_exp
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    linarith [Real.pi_pos]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    linarith [Real.pi_pos]

/-- Exact formula for `(wLine N (uParam N U t)) ^ (-s)` for `s = σ + i γ`. -/
lemma wLine_uParam_cpow_neg {N U t σ γ : ℝ} (hN : 0 < N) (hU : 0 < U) (hT : 1 ≤ N * U)
    (ht1 : -1 / 2 ≤ t) (ht2 : t ≤ 3 / 2) :
    (wLine N (uParam N U t)) ^ (-((σ : ℂ) + (γ : ℂ) * I)) =
      (((2 * Real.pi * U) ^ (-σ) * Real.exp (-σ * t) *
        Real.exp (-γ * (Real.pi / 2 - yDamp (N * U) t)) : ℝ) : ℂ) *
      Complex.exp (((-γ * Real.log (2 * Real.pi * U) + σ * (Real.pi / 2 - yDamp (N * U) t) - γ * t : ℝ) : ℂ) * I) := by
  have hw_ne : wLine N (uParam N U t) ≠ 0 := by
    rw [wLine_uParam_eq hN hU hT ht1 ht2]
    exact Complex.exp_ne_zero _
  rw [Complex.cpow_def_of_ne_zero hw_ne, wLine_uParam_log hN hU hT ht1 ht2]
  have hr_pos : 0 < 2 * Real.pi * U := by positivity
  have hlog_split : Real.log (2 * Real.pi * U * Real.exp t) = Real.log (2 * Real.pi * U) + t := by
    rw [Real.log_mul hr_pos.ne' (Real.exp_pos t).ne', Real.log_exp]
  rw [hlog_split]
  have hreal_exp : (((2 * Real.pi * U) ^ (-σ) * Real.exp (-σ * t) *
      Real.exp (-γ * (Real.pi / 2 - yDamp (N * U) t)) : ℝ) : ℂ) =
      Complex.exp (((-σ * Real.log (2 * Real.pi * U) - σ * t - γ * (Real.pi / 2 - yDamp (N * U) t) : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_exp]
    congr 1
    rw [Real.rpow_def_of_pos hr_pos, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [hreal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- Product of `w(u(t))^{-(σ - i a)}` and `conj(w(u(t))^{-(σ - i b)})` matches `OscillatoryKernel`! -/
lemma wLine_uParam_cpow_mul_conj {N U t σ a b : ℝ} (hN : 0 < N) (hU : 0 < U) (hT : 1 ≤ N * U)
    (ht1 : -1 / 2 ≤ t) (ht2 : t ≤ 3 / 2) :
    (wLine N (uParam N U t)) ^ (-((σ : ℂ) + ((-a : ℝ) : ℂ) * I)) *
      starRingEnd ℂ ((wLine N (uParam N U t)) ^ (-((σ : ℂ) + ((-b : ℝ) : ℂ) * I))) =
      (((2 * Real.pi * U) ^ (-2 * σ) * Real.exp (-2 * σ * t) *
        Real.exp ((a + b) * Real.pi / 2) * Real.exp (-(a + b) * yDamp (N * U) t) : ℝ) : ℂ) *
      Complex.exp (((a - b) * Real.log (2 * Real.pi * U) : ℝ) * I) *
      Complex.exp (((a - b) * t : ℝ) * I) := by
  rw [wLine_uParam_cpow_neg hN hU hT ht1 ht2 (σ := σ) (γ := -a),
      wLine_uParam_cpow_neg hN hU hT ht1 ht2 (σ := σ) (γ := -b)]
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (((-(-b) * Real.log (2 * Real.pi * U) + σ * (Real.pi / 2 - yDamp (N * U) t) - (-b) * t : ℝ) : ℂ) * I) =
      (((-(b * Real.log (2 * Real.pi * U) + σ * (Real.pi / 2 - yDamp (N * U) t) + b * t) : ℝ) : ℂ) * I) := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [hconj]
  have hr_pos : 0 < 2 * Real.pi * U := by positivity
  have hreal_prod :
      ((2 * Real.pi * U) ^ (-σ) * Real.exp (-σ * t) * Real.exp (-(-a) * (Real.pi / 2 - yDamp (N * U) t))) *
      ((2 * Real.pi * U) ^ (-σ) * Real.exp (-σ * t) * Real.exp (-(-b) * (Real.pi / 2 - yDamp (N * U) t))) =
      (2 * Real.pi * U) ^ (-2 * σ) * Real.exp (-2 * σ * t) *
        Real.exp ((a + b) * Real.pi / 2) * Real.exp (-(a + b) * yDamp (N * U) t) := by
    have hp : (2 * Real.pi * U) ^ (-σ) * (2 * Real.pi * U) ^ (-σ) = (2 * Real.pi * U) ^ (-2 * σ) := by
      rw [← Real.rpow_add hr_pos]; congr 1; ring
    have he1 : Real.exp (-σ * t) * Real.exp (-σ * t) = Real.exp (-2 * σ * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(-a) * (Real.pi / 2 - yDamp (N * U) t)) *
        Real.exp (-(-b) * (Real.pi / 2 - yDamp (N * U) t)) =
        Real.exp ((a + b) * Real.pi / 2) * Real.exp (-(a + b) * yDamp (N * U) t) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc _ = ((2 * Real.pi * U) ^ (-σ) * (2 * Real.pi * U) ^ (-σ)) *
              (Real.exp (-σ * t) * Real.exp (-σ * t)) *
              (Real.exp (-(-a) * (Real.pi / 2 - yDamp (N * U) t)) *
                Real.exp (-(-b) * (Real.pi / 2 - yDamp (N * U) t))) := by ring
      _ = _ := by rw [hp, he1, he2]; ring
  have hexp_prod :
      Complex.exp (((-(-a) * Real.log (2 * Real.pi * U) + σ * (Real.pi / 2 - yDamp (N * U) t) - (-a) * t : ℝ) : ℂ) * I) *
      Complex.exp (((-(b * Real.log (2 * Real.pi * U) + σ * (Real.pi / 2 - yDamp (N * U) t) + b * t) : ℝ) : ℂ) * I) =
      Complex.exp (((a - b) * Real.log (2 * Real.pi * U) : ℝ) * I) *
      Complex.exp (((a - b) * t : ℝ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  calc _ = (((((2 * Real.pi * U) ^ (-σ) * Real.exp (-σ * t) * Real.exp (-(-a) * (Real.pi / 2 - yDamp (N * U) t))) *
            ((2 * Real.pi * U) ^ (-σ) * Real.exp (-σ * t) * Real.exp (-(-b) * (Real.pi / 2 - yDamp (N * U) t)))) : ℝ) : ℂ) *
            (Complex.exp (((-(-a) * Real.log (2 * Real.pi * U) + σ * (Real.pi / 2 - yDamp (N * U) t) - (-a) * t : ℝ) : ℂ) * I) *
            Complex.exp (((-(b * Real.log (2 * Real.pi * U) + σ * (Real.pi / 2 - yDamp (N * U) t) + b * t) : ℝ) : ℂ) * I)) := by
          push_cast; ring
    _ = _ := by rw [hreal_prod, hexp_prod]; ring

/-- Dyadic L2 bound for a finite sum over critical-line zeros with `Im(ρ) ≤ 0`. -/
private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using intervalIntegrable_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum s f a b fun j hj => hf j (Finset.mem_insert_of_mem hj))]
    rw [ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

set_option maxHeartbeats 600000 in
lemma zero_sum_neg_dyadic_l2 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2)
    {N U : ℝ} (hN : 3 ≤ N) (hU : 0 < U) (hT : 1 ≤ N * U)
    (Z : Finset ℂ) (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1 ∧ χ.LFunction ρ = 0 ∧ ρ.im ≤ 0) :
    ∫ t in (-1 / 2 : ℝ)..(3 / 2 : ℝ),
      bump t * (U * jacT (N * U) t) * Real.exp t *
        ‖∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ‖ ^ 2 ≤
      10 ^ 18 * (N * U) * (Real.log ((q : ℝ) * (2 + N * U)) + 2) ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hTpos : 0 < N * U := by linarith
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast q.pos_of_neZero
  set T := N * U
  set LqT := Real.log ((q : ℝ) * (2 + T)) + 2
  have hLqT_pos : 0 < LqT := by
    have : 0 ≤ Real.log ((q : ℝ) * (2 + T)) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (by linarith))
    linarith
  -- Coefficient for each zero ρ: c(ρ) = m_ρ * Γ(ρ)
  let c : ℂ → ℂ := fun ρ => (analyticOrderNatAt χ.LFunction ρ : ℂ) * Complex.Gamma ρ
  -- Rewrite the integrand using ‖∑‖^2 = Re (∑∑ ...)
  have hnorm_sq : ∀ t ∈ Set.uIcc (-1 / 2 : ℝ) (3 / 2 : ℝ),
      (((bump t * (U * jacT T t) * Real.exp t : ℝ) : ℂ) *
        ((‖∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ‖ ^ 2 : ℝ) : ℂ)) =
      ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z,
        (c ρ₁ * starRingEnd ℂ (c ρ₂) *
          ((2 * Real.pi)⁻¹ * Complex.exp (((-ρ₁.im - (-ρ₂.im)) * Real.log (2 * Real.pi * U) : ℝ) * I)) *
          ((Real.exp ((-ρ₁.im + -ρ₂.im) * Real.pi / 2) : ℝ) : ℂ)) *
        (((bump t * jacT T t * Real.exp (-(-ρ₁.im + -ρ₂.im) * yDamp T t) : ℝ) : ℂ) *
          Complex.exp (((-ρ₁.im - (-ρ₂.im)) * t : ℝ) * I)) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 3 / 2)] at ht
    have hsq_eq : ((‖∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ‖ ^ 2 : ℝ) : ℂ) =
        (∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ) *
        starRingEnd ℂ (∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsq_eq, map_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ₁ hρ₁
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ₂ hρ₂
    have hre1 : ρ₁.re = 1 / 2 := hGRH ρ₁ (hZ ρ₁ hρ₁).1 (hZ ρ₁ hρ₁).2.1 (hZ ρ₁ hρ₁).2.2.1
    have hre2 : ρ₂.re = 1 / 2 := hGRH ρ₂ (hZ ρ₂ hρ₂).1 (hZ ρ₂ hρ₂).2.1 (hZ ρ₂ hρ₂).2.2.1
    have hρ₁_eq : ρ₁ = ((1 / 2 : ℝ) : ℂ) + ((-(-ρ₁.im) : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [hre1]
    have hρ₂_eq : ρ₂ = ((1 / 2 : ℝ) : ℂ) + ((-(-ρ₂.im) : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [hre2]
    have hmul := wLine_uParam_cpow_mul_conj hN0 hU hT ht.1 ht.2 (σ := 1 / 2) (a := -ρ₁.im) (b := -ρ₂.im)
    rw [show (-2 * (1 / 2 : ℝ)) = -1 by ring, Real.rpow_neg_one, neg_one_mul] at hmul
    unfold gammaKernel
    rw [map_mul, map_mul]
    have hcp1 : (wLine N (uParam N U t)) ^ (-ρ₁) =
        (wLine N (uParam N U t)) ^ (-(((1 / 2 : ℝ) : ℂ) + ((-(-ρ₁.im) : ℝ) : ℂ) * I)) := by
      rw [← hρ₁_eq]
    have hcp2 : (wLine N (uParam N U t)) ^ (-ρ₂) =
        (wLine N (uParam N U t)) ^ (-(((1 / 2 : ℝ) : ℂ) + ((-(-ρ₂.im) : ℝ) : ℂ) * I)) := by
      rw [← hρ₂_eq]
    rw [hcp1, hcp2]
    have hcancel : U * Real.exp t * ((2 * Real.pi * U)⁻¹ * Real.exp (-t)) = (2 * Real.pi)⁻¹ := by
      have hexp1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h1 : U * Real.exp t * ((2 * Real.pi * U)⁻¹ * Real.exp (-t)) =
          (U * (2 * Real.pi * U)⁻¹) * (Real.exp t * Real.exp (-t)) := by ring
      rw [h1, hexp1, mul_one]
      field_simp [hU.ne', Real.pi_pos.ne']
    calc _ = (c ρ₁ * starRingEnd ℂ (c ρ₂)) *
            (((bump t * (U * jacT T t) * Real.exp t : ℝ) : ℂ) *
              ((wLine N (uParam N U t)) ^ (-(((1 / 2 : ℝ) : ℂ) + ((-(-ρ₁.im) : ℝ) : ℂ) * I)) *
                starRingEnd ℂ ((wLine N (uParam N U t)) ^ (-(((1 / 2 : ℝ) : ℂ) + ((-(-ρ₂.im) : ℝ) : ℂ) * I))))) := by
          dsimp only [c]; rw [map_mul]; ring
      _ = (c ρ₁ * starRingEnd ℂ (c ρ₂)) *
            ((((bump t * (U * jacT T t) * Real.exp t) *
                ((2 * Real.pi * U)⁻¹ * Real.exp (-t) * Real.exp ((-ρ₁.im + -ρ₂.im) * Real.pi / 2) *
                  Real.exp (-(-ρ₁.im + -ρ₂.im) * yDamp T t))) : ℝ) : ℂ) *
            Complex.exp (((-ρ₁.im - (-ρ₂.im)) * Real.log (2 * Real.pi * U) : ℝ) * I) *
            Complex.exp (((-ρ₁.im - (-ρ₂.im)) * t : ℝ) * I) := by
          rw [hmul]; dsimp only [T]; simp only [Complex.ofReal_mul]; ring
      _ = _ := by
          have hreal_eq :
              (bump t * (U * jacT T t) * Real.exp t) *
                ((2 * Real.pi * U)⁻¹ * Real.exp (-t) * Real.exp ((-ρ₁.im + -ρ₂.im) * Real.pi / 2) *
                  Real.exp (-(-ρ₁.im + -ρ₂.im) * yDamp T t)) =
              (2 * Real.pi)⁻¹ * Real.exp ((-ρ₁.im + -ρ₂.im) * Real.pi / 2) *
                (bump t * jacT T t * Real.exp (-(-ρ₁.im + -ρ₂.im) * yDamp T t)) := by
            calc _ = (U * Real.exp t * ((2 * Real.pi * U)⁻¹ * Real.exp (-t))) *
                      Real.exp ((-ρ₁.im + -ρ₂.im) * Real.pi / 2) *
                      (bump t * jacT T t * Real.exp (-(-ρ₁.im + -ρ₂.im) * yDamp T t)) := by ring
              _ = _ := by rw [hcancel]
          rw [hreal_eq, Complex.ofReal_mul, Complex.ofReal_mul]
          ring
  -- Integrate term-by-term and apply norm_osc_kernel_le to each (ρ₁, ρ₂)
  have hterm_int : ∀ ρ₁ ∈ Z, ∀ ρ₂ ∈ Z,
      IntervalIntegrable (fun t =>
        (((bump t * jacT T t * Real.exp (-(-ρ₁.im + -ρ₂.im) * yDamp T t) : ℝ) : ℂ) *
          Complex.exp (((-ρ₁.im - (-ρ₂.im)) * t : ℝ) * I))) volume (-1 / 2) (3 / 2) := by
    intro ρ₁ _ ρ₂ _
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 3 / 2)]
    intro t ht
    have hsr_pos : 0 < 1 - (xScale T t) ^ 2 := by linarith [one_sub_xScale_sq_ge hT ht.1 ht.2]
    have hbump_c : ContinuousAt bump t := (hasDerivAt_bump t).continuousAt
    have hjac_c : ContinuousAt (jacT T) t := (hasDerivAt_jacT hT ht.1 ht.2).continuousAt
    have hyd_c : ContinuousAt (yDamp T) t := (hasDerivAt_yDamp hT ht.1 ht.2).continuousAt
    have hreal_c : ContinuousAt (fun s => bump s * jacT T s * Real.exp (-(-ρ₁.im + -ρ₂.im) * yDamp T s)) t :=
      (hbump_c.mul hjac_c).mul (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hyd_c))
    have hexp_c : ContinuousAt (fun s => Complex.exp (((-ρ₁.im - (-ρ₂.im)) * s : ℝ) * I)) t :=
      Complex.continuous_exp.continuousAt.comp
        ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul continuousAt_id)).mul continuousAt_const)
    exact ((Complex.continuous_ofReal.continuousAt.comp hreal_c).mul hexp_c).continuousWithinAt
  have hlhs_eq :
      ((∫ t in (-1 / 2 : ℝ)..(3 / 2 : ℝ),
        bump t * (U * jacT T t) * Real.exp t *
          ‖∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ‖ ^ 2 : ℝ) : ℂ) =
      ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z,
        (c ρ₁ * starRingEnd ℂ (c ρ₂) *
          ((2 * Real.pi)⁻¹ * Complex.exp (((-ρ₁.im - (-ρ₂.im)) * Real.log (2 * Real.pi * U) : ℝ) * I)) *
          ((Real.exp ((-ρ₁.im + -ρ₂.im) * Real.pi / 2) : ℝ) : ℂ)) *
        ∫ t in (-1 / 2 : ℝ)..(3 / 2 : ℝ),
          (((bump t * jacT T t * Real.exp (-(-ρ₁.im + -ρ₂.im) * yDamp T t) : ℝ) : ℂ) *
            Complex.exp (((-ρ₁.im - (-ρ₂.im)) * t : ℝ) * I)) := by
    rw [← intervalIntegral.integral_ofReal]
    rw [intervalIntegral.integral_congr (fun t ht => (Complex.ofReal_mul _ _).trans (hnorm_sq t ht))]
    rw [intervalIntegral_sum]
    · apply Finset.sum_congr rfl
      intro ρ₁ hρ₁
      rw [intervalIntegral_sum]
      · apply Finset.sum_congr rfl
        intro ρ₂ hρ₂
        rw [intervalIntegral.integral_const_mul]
      · intro ρ₂ hρ₂
        exact (hterm_int ρ₁ hρ₁ ρ₂ hρ₂).const_mul _
    · intro ρ₁ hρ₁
      exact intervalIntegrable_finset_sum Z _ (-1 / 2) (3 / 2)
        fun ρ₂ hρ₂ => (hterm_int ρ₁ hρ₁ ρ₂ hρ₂).const_mul _
  -- Bound the norm of the RHS using gamma_half_decay + norm_osc_kernel_le
  have hnonneg : 0 ≤ ∫ t in (-1 / 2 : ℝ)..(3 / 2 : ℝ),
      bump t * (U * jacT T t) * Real.exp t *
        ‖∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ‖ ^ 2 := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    have hjac_nn : 0 ≤ jacT T t := by
      unfold jacT
      have := one_sub_xScale_sq_ge hT ht.1 ht.2
      positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (bump_nonneg t) (mul_nonneg hU.le hjac_nn)) (Real.exp_pos t).le) (sq_nonneg _)
  have hbound_pairs :
      ∫ t in (-1 / 2 : ℝ)..(3 / 2 : ℝ),
        bump t * (U * jacT T t) * Real.exp t *
          ‖∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ‖ ^ 2 ≤
      10000000 * ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z,
        ((analyticOrderNatAt χ.LFunction ρ₁ : ℝ) * Real.exp (-(-ρ₁.im) / (64 * T))) *
        ((analyticOrderNatAt χ.LFunction ρ₂ : ℝ) * Real.exp (-(-ρ₂.im) / (64 * T))) /
        (1 + (-ρ₁.im - (-ρ₂.im)) ^ 2) := by
    have hle : ∫ t in (-1 / 2 : ℝ)..(3 / 2 : ℝ),
        bump t * (U * jacT T t) * Real.exp t *
          ‖∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ‖ ^ 2 =
        ‖((∫ t in (-1 / 2 : ℝ)..(3 / 2 : ℝ),
          bump t * (U * jacT T t) * Real.exp t *
            ‖∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    rw [hle, hlhs_eq]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ρ₁ hρ₁
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ρ₂ hρ₂
    have ha : 0 ≤ -ρ₁.im := by linarith [(hZ ρ₁ hρ₁).2.2.2]
    have hb : 0 ≤ -ρ₂.im := by linarith [(hZ ρ₂ hρ₂).2.2.2]
    have hre1 : ρ₁.re = 1 / 2 := hGRH ρ₁ (hZ ρ₁ hρ₁).1 (hZ ρ₁ hρ₁).2.1 (hZ ρ₁ hρ₁).2.2.1
    have hre2 : ρ₂.re = 1 / 2 := hGRH ρ₂ (hZ ρ₂ hρ₂).1 (hZ ρ₂ hρ₂).2.1 (hZ ρ₂ hρ₂).2.2.1
    have hg1 := gamma_half_decay hre1
    have hg2 := gamma_half_decay hre2
    rw [abs_of_nonpos (hZ ρ₁ hρ₁).2.2.2] at hg1
    rw [abs_of_nonpos (hZ ρ₂ hρ₂).2.2.2] at hg2
    have hosc := norm_osc_kernel_le hT ha hb
    have hc1 : ‖c ρ₁‖ ≤ (analyticOrderNatAt χ.LFunction ρ₁ : ℝ) * (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * (-ρ₁.im) / 2)) := by
      dsimp only [c]
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left hg1 (Nat.cast_nonneg _)
    have hc2 : ‖starRingEnd ℂ (c ρ₂)‖ ≤ (analyticOrderNatAt χ.LFunction ρ₂ : ℝ) * (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * (-ρ₂.im) / 2)) := by
      rw [Complex.norm_conj]
      dsimp only [c]
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left hg2 (Nat.cast_nonneg _)
    have hnorm_pref : ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * Complex.exp (((-ρ₁.im - (-ρ₂.im)) * Real.log (2 * Real.pi * U) : ℝ) * I)‖ =
        (2 * Real.pi)⁻¹ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (by positivity))]
    have hnorm_prod : ‖c ρ₁ * starRingEnd ℂ (c ρ₂) *
        ((2 * Real.pi)⁻¹ * Complex.exp (((-ρ₁.im - (-ρ₂.im)) * Real.log (2 * Real.pi * U) : ℝ) * I)) *
        ((Real.exp ((-ρ₁.im + -ρ₂.im) * Real.pi / 2) : ℝ) : ℂ)‖ ≤
        (analyticOrderNatAt χ.LFunction ρ₁ : ℝ) * (analyticOrderNatAt χ.LFunction ρ₂ : ℝ) := by
      rw [norm_mul, norm_mul, norm_mul, hnorm_pref, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      have hmul12 := mul_le_mul hc1 hc2 (norm_nonneg _) (by positivity)
      have hmul_all := mul_le_mul_of_nonneg_right hmul12 (by positivity : 0 ≤ (2 * Real.pi)⁻¹ * Real.exp ((-ρ₁.im + -ρ₂.im) * Real.pi / 2))
      have hassoc : ‖c ρ₁‖ * ‖starRingEnd ℂ (c ρ₂)‖ * (2 * Real.pi)⁻¹ * Real.exp ((-ρ₁.im + -ρ₂.im) * Real.pi / 2) =
          (‖c ρ₁‖ * ‖starRingEnd ℂ (c ρ₂)‖) * ((2 * Real.pi)⁻¹ * Real.exp ((-ρ₁.im + -ρ₂.im) * Real.pi / 2)) := by ring
      rw [hassoc]
      refine hmul_all.trans_eq ?_
      have hsq2pi : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
        Real.mul_self_sqrt (by positivity)
      have hexp_cancel : Real.exp (-Real.pi * (-ρ₁.im) / 2) * Real.exp (-Real.pi * (-ρ₂.im) / 2) *
          Real.exp ((-ρ₁.im + -ρ₂.im) * Real.pi / 2) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        have : -Real.pi * (-ρ₁.im) / 2 + -Real.pi * (-ρ₂.im) / 2 + (-ρ₁.im + -ρ₂.im) * Real.pi / 2 = 0 := by ring
        rw [this, Real.exp_zero]
      calc _ = (analyticOrderNatAt χ.LFunction ρ₁ : ℝ) * (analyticOrderNatAt χ.LFunction ρ₂ : ℝ) *
                ((Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) * (2 * Real.pi)⁻¹) *
                (Real.exp (-Real.pi * (-ρ₁.im) / 2) * Real.exp (-Real.pi * (-ρ₂.im) / 2) *
                  Real.exp ((-ρ₁.im + -ρ₂.im) * Real.pi / 2)) := by ring
        _ = (analyticOrderNatAt χ.LFunction ρ₁ : ℝ) * (analyticOrderNatAt χ.LFunction ρ₂ : ℝ) := by
            rw [hsq2pi, mul_inv_cancel₀ (by positivity), hexp_cancel]; ring
    rw [norm_mul]
    calc _ ≤ ((analyticOrderNatAt χ.LFunction ρ₁ : ℝ) * (analyticOrderNatAt χ.LFunction ρ₂ : ℝ)) *
              (10000000 * Real.exp (-(-ρ₁.im + -ρ₂.im) / (64 * T)) / (1 + (-ρ₁.im - (-ρ₂.im)) ^ 2)) :=
            mul_le_mul hnorm_prod hosc (norm_nonneg _) (by positivity)
      _ = 10000000 * (((analyticOrderNatAt χ.LFunction ρ₁ : ℝ) * Real.exp (-(-ρ₁.im) / (64 * T))) *
            ((analyticOrderNatAt χ.LFunction ρ₂ : ℝ) * Real.exp (-(-ρ₂.im) / (64 * T))) /
            (1 + (-ρ₁.im - (-ρ₂.im)) ^ 2)) := by
            have he : Real.exp (-(-ρ₁.im + -ρ₂.im) / (64 * T)) =
                Real.exp (-(-ρ₁.im) / (64 * T)) * Real.exp (-(-ρ₂.im) / (64 * T)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [he]; ring
  -- Now bucket zeros into unit intervals [k, k+1) and apply sum_inv_one_add_sq_le!
  let bucket : ℂ → ℕ := fun ρ => Nat.floor (-ρ.im)
  let S_idx : Finset ℕ := Z.image bucket
  let m : ℕ → ℝ := fun k =>
    ∑ ρ ∈ Z.filter (fun ρ => bucket ρ = k),
      (analyticOrderNatAt χ.LFunction ρ : ℝ) * Real.exp (-(-ρ.im) / (64 * T))
  have hm_nn : ∀ k, 0 ≤ m k := fun k =>
    Finset.sum_nonneg fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  -- Compare 1/(1 + (a - b)^2) ≤ 4 / (1 + (⌊a⌋ - ⌊b⌋)^2)
  have hinv_bucket : ∀ ρ₁ ∈ Z, ∀ ρ₂ ∈ Z,
      1 / (1 + (-ρ₁.im - (-ρ₂.im)) ^ 2) ≤
        4 / (1 + ((bucket ρ₁ : ℝ) - (bucket ρ₂ : ℝ)) ^ 2) := by
    intro ρ₁ hρ₁ ρ₂ hρ₂
    have ha : 0 ≤ -ρ₁.im := by linarith [(hZ ρ₁ hρ₁).2.2.2]
    have hb : 0 ≤ -ρ₂.im := by linarith [(hZ ρ₂ hρ₂).2.2.2]
    have h1 := Nat.floor_le ha
    have h1' := Nat.lt_floor_add_one (-ρ₁.im)
    have h2 := Nat.floor_le hb
    have h2' := Nat.lt_floor_add_one (-ρ₂.im)
    have hdiff : |(bucket ρ₁ : ℝ) - (bucket ρ₂ : ℝ)| ≤ |-ρ₁.im - (-ρ₂.im)| + 1 := by
      dsimp only [bucket]
      rw [abs_le]
      constructor <;> linarith [le_abs_self (-ρ₁.im - (-ρ₂.im)), neg_le_abs (-ρ₁.im - (-ρ₂.im))]
    have hsq : ((bucket ρ₁ : ℝ) - (bucket ρ₂ : ℝ)) ^ 2 ≤ 2 * (-ρ₁.im - (-ρ₂.im)) ^ 2 + 2 := by
      have hsq1 : ((bucket ρ₁ : ℝ) - (bucket ρ₂ : ℝ)) ^ 2 ≤ (|-ρ₁.im - (-ρ₂.im)| + 1) ^ 2 := by
        rw [← sq_abs ((bucket ρ₁ : ℝ) - (bucket ρ₂ : ℝ))]
        exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      have hsq2 : (|-ρ₁.im - (-ρ₂.im)| + 1) ^ 2 ≤ 2 * (-ρ₁.im - (-ρ₂.im)) ^ 2 + 2 := by
        nlinarith [sq_nonneg (|-ρ₁.im - (-ρ₂.im)| - 1), sq_abs (-ρ₁.im - (-ρ₂.im))]
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hbucket_sum :
      ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z,
        ((analyticOrderNatAt χ.LFunction ρ₁ : ℝ) * Real.exp (-(-ρ₁.im) / (64 * T))) *
        ((analyticOrderNatAt χ.LFunction ρ₂ : ℝ) * Real.exp (-(-ρ₂.im) / (64 * T))) /
        (1 + (-ρ₁.im - (-ρ₂.im)) ^ 2) ≤
      4 * ∑ k ∈ S_idx, ∑ l ∈ S_idx, m k * m l / (1 + ((k : ℝ) - (l : ℝ)) ^ 2) := by
    have hstep1 :
        ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z,
          ((analyticOrderNatAt χ.LFunction ρ₁ : ℝ) * Real.exp (-(-ρ₁.im) / (64 * T))) *
          ((analyticOrderNatAt χ.LFunction ρ₂ : ℝ) * Real.exp (-(-ρ₂.im) / (64 * T))) /
          (1 + (-ρ₁.im - (-ρ₂.im)) ^ 2) ≤
        4 * ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z,
          ((analyticOrderNatAt χ.LFunction ρ₁ : ℝ) * Real.exp (-(-ρ₁.im) / (64 * T))) *
          ((analyticOrderNatAt χ.LFunction ρ₂ : ℝ) * Real.exp (-(-ρ₂.im) / (64 * T))) /
          (1 + ((bucket ρ₁ : ℝ) - (bucket ρ₂ : ℝ)) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro ρ₁ hρ₁
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro ρ₂ hρ₂
      have hnn : 0 ≤ ((analyticOrderNatAt χ.LFunction ρ₁ : ℝ) * Real.exp (-(-ρ₁.im) / (64 * T))) *
          ((analyticOrderNatAt χ.LFunction ρ₂ : ℝ) * Real.exp (-(-ρ₂.im) / (64 * T))) := by positivity
      calc _ = (((analyticOrderNatAt χ.LFunction ρ₁ : ℝ) * Real.exp (-(-ρ₁.im) / (64 * T))) *
                ((analyticOrderNatAt χ.LFunction ρ₂ : ℝ) * Real.exp (-(-ρ₂.im) / (64 * T)))) *
                (1 / (1 + (-ρ₁.im - (-ρ₂.im)) ^ 2)) := by ring
        _ ≤ (((analyticOrderNatAt χ.LFunction ρ₁ : ℝ) * Real.exp (-(-ρ₁.im) / (64 * T))) *
                ((analyticOrderNatAt χ.LFunction ρ₂ : ℝ) * Real.exp (-(-ρ₂.im) / (64 * T)))) *
                (4 / (1 + ((bucket ρ₁ : ℝ) - (bucket ρ₂ : ℝ)) ^ 2)) :=
              mul_le_mul_of_nonneg_left (hinv_bucket ρ₁ hρ₁ ρ₂ hρ₂) hnn
        _ = _ := by ring
    refine hstep1.trans_eq ?_
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := bucket) (t := S_idx) (fun ρ hρ => Finset.mem_image_of_mem bucket hρ)]
    apply Finset.sum_congr rfl
    intro k _
    have hinner : ∀ ρ₁ ∈ Z.filter (fun ρ => bucket ρ = k),
        ∑ ρ₂ ∈ Z,
          ((analyticOrderNatAt χ.LFunction ρ₁ : ℝ) * Real.exp (-(-ρ₁.im) / (64 * T))) *
          ((analyticOrderNatAt χ.LFunction ρ₂ : ℝ) * Real.exp (-(-ρ₂.im) / (64 * T))) /
          (1 + ((bucket ρ₁ : ℝ) - (bucket ρ₂ : ℝ)) ^ 2) =
        ∑ l ∈ S_idx,
          ((analyticOrderNatAt χ.LFunction ρ₁ : ℝ) * Real.exp (-(-ρ₁.im) / (64 * T))) * m l /
          (1 + ((k : ℝ) - (l : ℝ)) ^ 2) := by
      intro ρ₁ hρ₁
      have hk1 : bucket ρ₁ = k := (Finset.mem_filter.mp hρ₁).2
      rw [← Finset.sum_fiberwise_of_maps_to (g := bucket) (t := S_idx) (fun ρ hρ => Finset.mem_image_of_mem bucket hρ)]
      apply Finset.sum_congr rfl
      intro l _
      dsimp only [m]
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro ρ₂ hρ₂
      have hl2 : bucket ρ₂ = l := (Finset.mem_filter.mp hρ₂).2
      rw [hk1, hl2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [m]
    rw [Finset.sum_mul, Finset.sum_div]
  have hschur := sum_inv_one_add_sq_le S_idx m hm_nn
  -- Bound each bucket mass m k via primitive_character_full_window_count
  have hm_bd : ∀ k : ℕ, m k ≤ 500 * Real.log ((q : ℝ) * (2 + (k : ℝ))) * Real.exp (-(k : ℝ) / (64 * T)) := by
    intro k
    have hcount := primitive_character_full_window_count χ hprim (-(k : ℝ) - 1 / 2) hGRH
    have hsub : Z.filter (fun ρ => bucket ρ = k) ⊆ (finite_character_zeros_in_window χ (-(k : ℝ) - 1 / 2) 1).toFinset := by
      intro ρ hρ
      have hmem := Finset.mem_filter.mp hρ
      have hz := hZ ρ hmem.1
      have hfl : Nat.floor (-ρ.im) = k := hmem.2
      have hle1 : (k : ℝ) ≤ -ρ.im := by rw [← hfl]; exact Nat.floor_le (by linarith [hz.2.2.2])
      have hlt2 : -ρ.im < (k : ℝ) + 1 := by rw [← hfl]; exact Nat.lt_floor_add_one _
      rw [Set.Finite.mem_toFinset]
      refine ⟨hz.1, hz.2.1, ?_, hz.2.2.1⟩
      rw [abs_le]
      constructor <;> linarith
    have hexp_le : ∀ ρ ∈ Z.filter (fun ρ => bucket ρ = k),
        Real.exp (-(-ρ.im) / (64 * T)) ≤ Real.exp (-(k : ℝ) / (64 * T)) := by
      intro ρ hρ
      have hfl : Nat.floor (-ρ.im) = k := (Finset.mem_filter.mp hρ).2
      have hle1 : (k : ℝ) ≤ -ρ.im := by rw [← hfl]; exact Nat.floor_le (by linarith [(hZ ρ (Finset.mem_filter.mp hρ).1).2.2.2])
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hsum_le : m k ≤ (∑ ρ ∈ (finite_character_zeros_in_window χ (-(k : ℝ) - 1 / 2) 1).toFinset,
        (analyticOrderNatAt χ.LFunction ρ : ℝ)) * Real.exp (-(k : ℝ) / (64 * T)) := by
      dsimp only [m]
      calc _ ≤ ∑ ρ ∈ Z.filter (fun ρ => bucket ρ = k),
                (analyticOrderNatAt χ.LFunction ρ : ℝ) * Real.exp (-(k : ℝ) / (64 * T)) :=
              Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left (hexp_le ρ hρ) (Nat.cast_nonneg _)
        _ = (∑ ρ ∈ Z.filter (fun ρ => bucket ρ = k), (analyticOrderNatAt χ.LFunction ρ : ℝ)) *
              Real.exp (-(k : ℝ) / (64 * T)) := by rw [← Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _))
              (Real.exp_pos _).le
    have hlog_cmp : Real.log ((q : ℝ) * (2 + |-(k : ℝ) - 1 / 2|)) ≤ 2 * Real.log ((q : ℝ) * (2 + (k : ℝ))) := by
      have habs : |-(k : ℝ) - 1 / 2| = (k : ℝ) + 1 / 2 := by
        rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) k] : -(k : ℝ) - 1 / 2 < 0)]; ring
      rw [habs]
      have h1 : (q : ℝ) * (2 + ((k : ℝ) + 1 / 2)) ≤ ((q : ℝ) * (2 + (k : ℝ))) ^ 2 := by
        have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
        have hq2 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith [hq1]
        have hk2 : 2 + ((k : ℝ) + 1 / 2) ≤ (2 + (k : ℝ)) ^ 2 := by nlinarith [hk0]
        calc (q : ℝ) * (2 + ((k : ℝ) + 1 / 2))
            ≤ (q : ℝ) ^ 2 * (2 + (k : ℝ)) ^ 2 := mul_le_mul hq2 hk2 (by linarith) (by positivity)
          _ = ((q : ℝ) * (2 + (k : ℝ))) ^ 2 := by ring
      calc Real.log ((q : ℝ) * (2 + ((k : ℝ) + 1 / 2)))
          ≤ Real.log (((q : ℝ) * (2 + (k : ℝ))) ^ 2) := Real.log_le_log (by positivity) h1
        _ = 2 * Real.log ((q : ℝ) * (2 + (k : ℝ))) := by rw [Real.log_pow]; ring
    have hconst : 10 / Real.log (23 / 22) ≤ 500 / 2 := by
      have hlog_ge : (1 / 25 : ℝ) ≤ Real.log (23 / 22) := by
        have h1 : 1 - (22 / 23 : ℝ) ≤ Real.log (23 / 22) := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 22 / 23)
          rw [show Real.log (22 / 23) = -Real.log (23 / 22) by
            rw [← Real.log_inv]; norm_num] at this
          linarith
        linarith
      rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 23 / 22))]
      linarith
    have hlog_nn : 0 ≤ Real.log ((q : ℝ) * (2 + (k : ℝ))) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    have hcount' : (∑ ρ ∈ (finite_character_zeros_in_window χ (-(k : ℝ) - 1 / 2) 1).toFinset,
        (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤ 500 * Real.log ((q : ℝ) * (2 + (k : ℝ))) := by
      have h1 := hcount.trans (mul_le_mul_of_nonneg_left hlog_cmp (by positivity))
      have h2 : (10 / Real.log (23 / 22)) * (2 * Real.log ((q : ℝ) * (2 + (k : ℝ)))) =
          (2 * (10 / Real.log (23 / 22))) * Real.log ((q : ℝ) * (2 + (k : ℝ))) := by ring
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hlog_nn)
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hcount' (Real.exp_pos _).le)
  -- Sum m k ^ 2 using laplace_log_damp and geometric series!
  have hmk_sq : ∀ k : ℕ, m k ^ 2 ≤ (500 * (LqT + 6)) ^ 2 * Real.exp (-(k : ℝ) / (64 * T)) := by
    intro k
    have hlap := laplace_log_damp hq1 (show 1 ≤ 64 * T by linarith) (Nat.cast_nonneg k)
    have hlog64 : Real.log ((q : ℝ) * (2 + 64 * T)) ≤ Real.log ((q : ℝ) * (2 + T)) + 6 := by
      have h1 : (q : ℝ) * (2 + 64 * T) ≤ ((q : ℝ) * (2 + T)) * Real.exp 6 := by
        have he6 : (64 : ℝ) ≤ Real.exp 6 := by
          have h1 := Real.add_one_le_exp (1 : ℝ)
          have h6 : (2 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
          rw [← Real.exp_nat_mul] at h6
          norm_num at h6
          linarith
        have h2T : 2 + 64 * T ≤ (2 + T) * Real.exp 6 := by nlinarith [he6, hT]
        have hq0 : 0 ≤ (q : ℝ) := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h2T hq0]
      calc Real.log ((q : ℝ) * (2 + 64 * T))
          ≤ Real.log (((q : ℝ) * (2 + T)) * Real.exp 6) := Real.log_le_log (by positivity) h1
        _ = Real.log ((q : ℝ) * (2 + T)) + 6 := by
            rw [Real.log_mul (by positivity) (Real.exp_pos 6).ne', Real.log_exp]
    have hmk1 : m k ≤ 500 * (LqT + 6) * Real.exp (-(k : ℝ) / (128 * T)) := by
      calc m k ≤ 500 * (Real.log ((q : ℝ) * (2 + (k : ℝ))) * Real.exp (-(k : ℝ) / (64 * T))) := by
            linarith [hm_bd k]
        _ ≤ 500 * ((Real.log ((q : ℝ) * (2 + 64 * T)) + 2) * Real.exp (-(k : ℝ) / (2 * (64 * T)))) :=
            mul_le_mul_of_nonneg_left hlap (by norm_num)
        _ ≤ 500 * ((LqT + 6) * Real.exp (-(k : ℝ) / (128 * T))) := by
            rw [show (2 : ℝ) * (64 * T) = 128 * T by ring]
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            dsimp only [LqT]; linarith
        _ = 500 * (LqT + 6) * Real.exp (-(k : ℝ) / (128 * T)) := by ring
    calc m k ^ 2
        ≤ (500 * (LqT + 6) * Real.exp (-(k : ℝ) / (128 * T))) ^ 2 := pow_le_pow_left₀ (hm_nn k) hmk1 2
      _ = (500 * (LqT + 6)) ^ 2 * (Real.exp (-(k : ℝ) / (128 * T))) ^ 2 := by ring
      _ = (500 * (LqT + 6)) ^ 2 * Real.exp (-(k : ℝ) / (64 * T)) := by
          rw [show Real.exp (-(k : ℝ) / (128 * T)) ^ 2 = Real.exp (-(k : ℝ) / (64 * T)) by
            rw [sq, ← Real.exp_add]; congr 1; ring]
  -- Geometric series bound ∑_{k ∈ S_idx} exp(-k / (64 T)) ≤ 65 T
  have hgeom : ∑ k ∈ S_idx, Real.exp (-(k : ℝ) / (64 * T)) ≤ 128 * T := by
    let r := Real.exp (-1 / (64 * T))
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
      exact div_neg_of_neg_of_pos (by norm_num) (by positivity))
    have hsum_r : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr0 hr1
    have hpow_eq : ∀ k : ℕ, Real.exp (-(k : ℝ) / (64 * T)) = r ^ k := fun k => by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hle_tsum : ∑ k ∈ S_idx, Real.exp (-(k : ℝ) / (64 * T)) ≤ (1 - r)⁻¹ := by
      simp_rw [hpow_eq]
      exact (hsum_r.sum_le_tsum S_idx (fun k _ => pow_nonneg hr0 k)).trans_eq (tsum_geometric_of_lt_one hr0 hr1)
    refine hle_tsum.trans ?_
    have h1mr : 1 / (128 * T) ≤ 1 - r := by
      have hx : 0 < 1 / (64 * T) := by positivity
      have hx_le : 1 / (64 * T) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have hexp := Real.add_one_le_exp (1 / (64 * T))
      -- exp(-x) ≤ 1 / (1 + x) = 1 - x / (1 + x) ≤ 1 - x / 2
      have hinv : r ≤ (1 + 1 / (64 * T))⁻¹ := by
        dsimp only [r]
        rw [show (-1 : ℝ) / (64 * T) = -(1 / (64 * T)) by ring, Real.exp_neg]
        exact inv_anti₀ (by positivity) (by linarith)
      have hsub : 1 - (1 + 1 / (64 * T))⁻¹ = (1 / (64 * T)) / (1 + 1 / (64 * T)) := by
        field_simp [show (1 : ℝ) + 1 / (64 * T) ≠ 0 by positivity]
        ring
      have hge2 : 1 / (128 * T) ≤ (1 / (64 * T)) / (1 + 1 / (64 * T)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 1 + 1 / (64 * T) ≤ 2 := by linarith
        nlinarith [show (128 * T) * (1 / (64 * T)) = 2 by field_simp [hTpos.ne']; ring]
      linarith
    rw [inv_le_comm₀ (by linarith) (by positivity)]
    simpa [one_div] using h1mr
  have hLqT_ge2 : 2 ≤ LqT := by
    have : 0 ≤ Real.log ((q : ℝ) * (2 + T)) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (by linarith))
    linarith
  have hsum_m2 : ∑ k ∈ S_idx, m k ^ 2 ≤ (2000 * LqT) ^ 2 * (128 * T) := by
    calc ∑ k ∈ S_idx, m k ^ 2
        ≤ ∑ k ∈ S_idx, (500 * (LqT + 6)) ^ 2 * Real.exp (-(k : ℝ) / (64 * T)) :=
          Finset.sum_le_sum fun k _ => hmk_sq k
      _ = (500 * (LqT + 6)) ^ 2 * ∑ k ∈ S_idx, Real.exp (-(k : ℝ) / (64 * T)) := by rw [← Finset.mul_sum]
      _ ≤ (2000 * LqT) ^ 2 * (128 * T) := by
          apply mul_le_mul _ hgeom (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
          exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  calc ∫ t in (-1 / 2 : ℝ)..(3 / 2 : ℝ),
        bump t * (U * jacT T t) * Real.exp t *
          ‖∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ‖ ^ 2
      ≤ 10000000 * (4 * (6 * ∑ k ∈ S_idx, m k ^ 2)) := by
        exact hbound_pairs.trans (mul_le_mul_of_nonneg_left (hbucket_sum.trans (mul_le_mul_of_nonneg_left hschur (by norm_num))) (by norm_num))
    _ ≤ 10000000 * (4 * (6 * ((2000 * LqT) ^ 2 * (128 * T)))) := by
        have := mul_le_mul_of_nonneg_left hsum_m2 (by norm_num : (0 : ℝ) ≤ 10000000 * 4 * 6)
        linarith
    _ ≤ 10 ^ 18 * T * LqT ^ 2 := by
        have : 0 ≤ T * LqT ^ 2 := by positivity
        nlinarith [show 10000000 * (4 * (6 * ((2000 * LqT) ^ 2 * (128 * T)))) = 122880000000000000 * (T * LqT ^ 2) by ring]

end

end KcDeviation
