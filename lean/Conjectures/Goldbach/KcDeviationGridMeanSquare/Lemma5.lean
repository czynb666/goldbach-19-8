import Mathlib
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.KcDeviationGridMeanSquare.OscillatoryKernel
import Conjectures.Goldbach.KcDeviationGridMeanSquare.SobolevAndMoment
import Conjectures.Goldbach.KcDeviationGridMeanSquare.ExplicitFormulaL2
import Conjectures.Goldbach.KcDeviationGridMeanSquare.ExplicitFormulaL2B

namespace KcDeviation

open Real Complex MeasureTheory Set Finset Filter ArithmeticFunction DirichletCharacter
open GoldbachDensity GoldbachDensityCircle GoldbachDensityProgression
open scoped Topology Interval

noncomputable section

/-- Auxiliary 4-term Cauchy-Schwarz inequality in `ℂ`. -/
private lemma norm_sq_four_add_le (a b c d : ℂ) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h1 : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    calc ‖a + b + c + d‖ ≤ ‖a + b + c‖ + ‖d‖ := norm_add_le _ _
      _ ≤ ‖a + b‖ + ‖c‖ + ‖d‖ := by linarith [norm_add_le (a + b) c]
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by linarith [norm_add_le a b]
  have h2 : ‖a + b + c + d‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

/-- Continuity of `u ↦ smoothedTwist χ (wLine N u)` on `ℝ`. -/
lemma continuous_smoothedTwist_wLine {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {N : ℝ} (hN : 1 ≤ N) :
    Continuous (fun u : ℝ => smoothedTwist χ (wLine N u)) := by
  unfold smoothedTwist
  refine continuous_tsum (fun n => ?_) (mangoldtWeight_summable hN) (fun n u => ?_)
  · have hw : Continuous (fun u : ℝ => wLine N u) := by
      unfold wLine
      exact continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    exact continuous_const.mul (Complex.continuous_exp.comp ((hw.mul continuous_const).neg))
  · rw [norm_mul, norm_mul, Complex.norm_exp, damped_norm]
    have hre : (-(wLine N u * (n : ℂ))).re = -(n : ℝ) / N := by
      have hN0 : 0 < N := by linarith
      simp [wLine, Complex.mul_re, div_eq_mul_inv]
      field_simp [hN0.ne']
    rw [hre, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
    have hχ : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _
    have h1 := mul_le_mul_of_nonneg_right hχ (vonMangoldt_nonneg (n := n))
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(n : ℝ) / N)).le
    linarith [one_mul (vonMangoldt n)]

private lemma twistIntegrand_integrable_right_local {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 0 < z.re) : Integrable (fun t : ℝ => twistIntegrand χ z (vertical 2 t)) := by
  have hG := gammaKernel_vertical_integrable hz (σ := 2) (by norm_num) (by norm_num)
  have hm (t : ℝ) : twistIntegrand χ z (vertical 2 t) =
      negLogL χ (verticalPoint 2 t) * gammaKernel z (vertical 2 t) := by
    simp [twistIntegrand, negLogL, logDeriv_apply, vertical, verticalPoint, neg_div]
  simp_rw [hm]
  apply (hG.norm.const_mul rightLineBound).mono'
    ((negLogL_continuous_right χ).aestronglyMeasurable.mul hG.aestronglyMeasurable)
  refine Filter.Eventually.of_forall fun t => ?_
  simp only [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (negLogL_bound_right χ (by simp [verticalPoint])) (norm_nonneg _)

set_option maxHeartbeats 1200000 in
/-- Dyadic L2 bound for a primitive character `χ mod q` on `[U, (3/2) U]` (`1/N ≤ U ≤ 1/2`). -/
theorem primitive_dyadic_l2_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2)
    {N U : ℝ} (hN : 3 ≤ N) (hU : 1 / N ≤ U) (hU1 : U ≤ 1 / 2) (hqN : (q : ℝ) ≤ N) :
    ∫ u in U..(3 / 2 * U),
      ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2 ≤
      10 ^ 21 * (1 + leftGammaConst ^ 2) * (N * U) * (Real.log (3 * N)) ^ 2 := by
  classical
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hU
  set T := N * U
  have hT : 1 ≤ T := by
    dsimp only [T]
    have := mul_le_mul_of_nonneg_left hU hN0.le
    have h1 : N * (1 / N) = 1 := by field_simp [hN0.ne']
    linarith
  have hTpos : 0 < T := by linarith
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast q.pos_of_neZero
  -- Choose t-independent horizontal contour heights u_n < 0 < v_n via primitive_good_contour
  let Hn : ℕ → ℝ := fun n => (n : ℝ) + 2
  have hHn : ∀ n : ℕ, 2 ≤ Hn n := fun n => by dsimp only [Hn]; linarith [Nat.cast_nonneg (α := ℝ) n]
  choose useq huseq vseq hvseq hsafe hhor _ using fun n => primitive_good_contour χ hprim (Hn n) (hHn n) hGRH
  have hHn_lim : Tendsto Hn atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp only [Hn]; linarith) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu_neg : ∀ n : ℕ, useq n < 0 := fun n => by linarith [(huseq n).2, hHn n]
  have hv_pos : ∀ n : ℕ, 0 < vseq n := fun n => by linarith [(hvseq n).1, hHn n]
  have hu_lim : Tendsto useq atTop atBot :=
    tendsto_atBot_mono (fun n => (huseq n).2) (tendsto_neg_atBot_iff.mpr hHn_lim)
  have hv_lim : Tendsto vseq atTop atTop :=
    tendsto_atTop_mono (fun n => (hvseq n).1) hHn_lim
  -- For each n, let Z_n be the finite set of critical zeros between useq n and vseq n
  have hrect_all : ∀ (n : ℕ) (t : ℝ),
      ∃ Z : Finset ℂ,
        (∀ z : ℂ, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ useq n < z.im ∧ z.im < vseq n ∧ χ.LFunction z = 0) ∧
        rectangleBoundary (1 / 4) 2 (useq n) (vseq n) (twistIntegrand χ (wLine N (uParam N U t))) =
          (2 * Real.pi * I) * ((if χ = 1 then (wLine N (uParam N U t))⁻¹ else 0) -
            ∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℂ) * gammaKernel (wLine N (uParam N U t)) z) := by
    intro n t
    have hre : 0 < (wLine N (uParam N U t)).re := by rw [wLine_re]; positivity
    obtain ⟨Z, hZ, hrect⟩ := character_weighted_rectangle_of_GRH χ (gammaKernel (wLine N (uParam N U t)))
      (fun _ hs => gammaKernel_analyticAt hre hs) (a := 1 / 4) (b := 2) (by norm_num) (by norm_num)
      (by norm_num) (hu_neg n) (hv_pos n) hGRH (hsafe n)
    refine ⟨Z, hZ, ?_⟩
    have hmass : gammaKernel (wLine N (uParam N U t)) 1 = (wLine N (uParam N U t))⁻¹ := by
      simp [gammaKernel, Complex.cpow_neg_one]
    rw [hmass] at hrect; exact hrect
  -- Extract the n-th zero Finset Z_n independent of t (by evaluating at t = 0)
  choose Zseq hZseq _ using fun n => hrect_all n 0
  -- Define the n-th explicit-formula approximant G n t
  let G : ℕ → ℝ → ℂ := fun n t =>
    -(∑ z ∈ Zseq n, (analyticOrderNatAt χ.LFunction z : ℂ) * gammaKernel (wLine N (uParam N U t)) z) +
      (1 / (2 * Real.pi) : ℂ) * ∫ γ in useq n..vseq n,
        twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)
  let E : ℝ → ℂ := fun u => smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)
  -- Step 1: Pointwise convergence G n t → E (uParam N U t) for every t ∈ ℝ
  have hG_tendsto : ∀ t : ℝ, Tendsto (fun n => G n t) atTop (𝓝 (E (uParam N U t))) := by
    intro t
    set z := wLine N (uParam N U t)
    have hz : 0 < z.re := by dsimp only [z]; rw [wLine_re]; positivity
    have hsm := smoothedTwist_eq_right_integral χ hz
    have hW_int : Integrable (fun γ : ℝ => twistIntegrand χ z (vertical 2 γ)) :=
      twistIntegrand_integrable_right_local χ hz
    have hR_lim : Tendsto (fun n => (1 / (2 * Real.pi) : ℝ) •
        ((∫ γ : ℝ, twistIntegrand χ z (vertical 2 γ)) -
          ∫ γ in useq n..vseq n, twistIntegrand χ z (vertical 2 γ))) atTop (𝓝 0) := by
      have h1 := (intervalIntegral_tendsto_integral hW_int hu_lim hv_lim).const_sub
        (∫ γ : ℝ, twistIntegrand χ z (vertical 2 γ))
      simpa only [sub_self, smul_zero] using h1.const_smul (1 / (2 * Real.pi) : ℝ)
    -- Horizontal edges tend to 0 for fixed z using primitive_good_contour bounds
    have hH_lim : ∀ (f : ℕ → ℝ), (∀ n, f n = useq n ∨ f n = vseq n) →
        Tendsto (fun n => gammaHorizontal χ z (f n)) atTop (𝓝 0) := by
      intro f hf
      rw [tendsto_zero_iff_norm_tendsto_zero]
      let c := z.re / ‖z‖
      let D : ℝ := 10 / Real.log (23 / 22)
      let K := contourLogDerivBound
      have hc : 0 < c := div_pos hz (hz.trans_le (Complex.re_le_norm z))
      have hD : 0 ≤ D := by dsimp only [D]; positivity [Real.log_pos (by norm_num : (1 : ℝ) < 23 / 22)]
      have hK : 0 ≤ K := contourLogDerivBound_pos.le
      obtain ⟨B, hB, hker⟩ := gammaKernel_strip_bound hz
      let M := 2 * (K * (4 + 3 * D) * (3 * (q : ℝ)) ^ 2) * (9 * B)
      have hM : 0 ≤ M := by dsimp only [M]; positivity
      have hedge : ∀ n : ℕ, ‖gammaHorizontal χ z (f n)‖ ≤ M * ((Hn n) ^ 4 * Real.exp (-c * Hn n)) := by
        intro n
        let R := Hn n
        let Y := Real.log ((q : ℝ) * (2 + (R + 1)))
        let A := K * (4 + 3 * D) * (3 * (q : ℝ)) ^ 2
        have hR : 2 ≤ R := hHn n
        have hR₀ : 0 ≤ R := by linarith
        have hft : R ≤ |f n| ∧ |f n| ≤ R + 1 := by
          rcases hf n with h1 | h1
          · rw [h1, abs_of_neg (hu_neg n)]; exact ⟨by linarith [(huseq n).2], by linarith [(huseq n).1]⟩
          · rw [h1, abs_of_pos (hv_pos n)]; exact hvseq n
        have hY : 0 ≤ Y := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (by linarith))
        have hY' : Y ≤ (3 * (q : ℝ)) * R := by
          have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < (q : ℝ) * (2 + (R + 1)))
          dsimp only [Y]
          nlinarith [mul_nonneg (show 0 ≤ (q : ℝ) by positivity) (show 0 ≤ 2 * R - 3 by linarith)]
        have hfac : 1 + 3 * (D * Y + 1) ≤ (4 + 3 * D) * ((3 * (q : ℝ)) * R) := by
          have hQ : 1 ≤ (3 * (q : ℝ)) * R := by nlinarith [mul_nonneg (sub_nonneg.mpr hq1) hR₀]
          nlinarith [mul_le_mul_of_nonneg_left hY' hD]
        have hld : K * (1 + 3 * (D * Y + 1)) * Y ≤ A * R ^ 2 := by
          have h := mul_le_mul (mul_le_mul_of_nonneg_left hfac hK) hY' hY (by positivity)
          exact h.trans_eq (by dsimp only [A]; ring)
        have hpol : (3 + |f n|) ^ 2 ≤ 9 * R ^ 2 := by
          have h := pow_le_pow_left₀ (by positivity : 0 ≤ 3 + |f n|) (by linarith [hft.2] : 3 + |f n| ≤ 3 * R) 2
          linarith
        have hep : Real.exp (-c * |f n|) ≤ Real.exp (-c * R) := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hft.1 (neg_nonpos.mpr hc.le))
        have hk : B * (3 + |f n|) ^ 2 * Real.exp (-c * |f n|) ≤ (9 * B) * R ^ 2 * Real.exp (-c * R) := by
          apply (mul_le_mul (mul_le_mul_of_nonneg_left hpol hB.le) hep (Real.exp_pos _).le (by positivity)).trans_eq
          ring
        have hb : ∀ σ ∈ Set.uIoc (1 / 4 : ℝ) 2,
            ‖twistIntegrand χ z (vertical σ (f n))‖ ≤ (A * R ^ 2) * ((9 * B) * R ^ 2 * Real.exp (-c * R)) := by
          intro σ hσ
          rw [Set.uIoc_of_le (by norm_num)] at hσ
          let s := vertical σ (f n)
          have hs : s.re = σ := by simp [s, vertical]
          have hs' : s.im = f n := by simp [s, vertical]
          have hh := hhor n s (hs ▸ hσ.1.le) (hs ▸ hσ.2) (hs' ▸ hf n)
          have hb' := hker s (hs ▸ hσ.1.le) (hs ▸ hσ.2)
          rw [hs'] at hb'
          change ‖-logDeriv χ.LFunction s * gammaKernel z s‖ ≤ _
          rw [norm_mul, norm_neg]
          exact mul_le_mul (hh.trans hld) (hb'.trans hk) (norm_nonneg _) (by dsimp only [A]; positivity)
        have hh := intervalIntegral.norm_integral_le_of_norm_le_const hb
        change ‖∫ σ : ℝ in (1 / 4)..2, twistIntegrand χ z (vertical σ (f n))‖ ≤ _
        apply hh.trans
        norm_num
        have hA : 0 ≤ A := by dsimp only [A]; positivity
        change _ ≤ (2 * A * (9 * B)) * (R ^ 4 * Real.exp (-(c * R)))
        nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hA hB.le) (pow_nonneg hR₀ 4)) (Real.exp_pos (-(c * R))).le]
      have hlim : Tendsto (fun n => M * ((Hn n) ^ 4 * Real.exp (-c * Hn n))) atTop (𝓝 0) := by
        have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 c hc).comp hHn_lim).const_mul M
        simpa only [Function.comp_def, Real.rpow_ofNat, mul_zero] using h
      exact squeeze_zero (fun _ => norm_nonneg _) hedge hlim
    -- Exact identity relating G n t and E (uParam N U t)
    have hdiff_eq : ∀ n : ℕ,
        E (uParam N U t) - G n t =
          ((1 / (2 * Real.pi) : ℝ) •
            ((∫ γ : ℝ, twistIntegrand χ z (vertical 2 γ)) -
              ∫ γ in useq n..vseq n, twistIntegrand χ z (vertical 2 γ))) -
          (1 / (2 * Real.pi * I)) * (gammaHorizontal χ z (useq n) - gammaHorizontal χ z (vseq n)) := by
      intro n
      obtain ⟨Z', hZ', hrect⟩ := hrect_all n t
      have hZeq : Z' = Zseq n := by ext ρ; rw [hZ', hZseq]
      rw [hZeq] at hrect
      have hden : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have hrect_def :
          rectangleBoundary (1 / 4) 2 (useq n) (vseq n) (twistIntegrand χ z) =
            gammaHorizontal χ z (useq n) - gammaHorizontal χ z (vseq n) +
            I * (∫ γ in useq n..vseq n, twistIntegrand χ z (vertical 2 γ)) -
            I * (∫ γ in useq n..vseq n, twistIntegrand χ z (vertical (1 / 4) γ)) := rfl
      have hdiv := congrArg (fun w => w / (2 * Real.pi * I)) (hrect_def.symm.trans hrect)
      rw [mul_div_cancel_left₀ _ hden] at hdiv
      change ((gammaHorizontal χ z (useq n) - gammaHorizontal χ z (vseq n) +
          I * (∫ γ in useq n..vseq n, twistIntegrand χ z (vertical 2 γ)) -
          I * (∫ γ in useq n..vseq n, twistIntegrand χ z (vertical (1 / 4) γ))) / (2 * Real.pi * I)) =
        (if χ = 1 then z⁻¹ else 0) - ∑ ρ ∈ Zseq n, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel z ρ at hdiv
      dsimp only [E, G]
      rw [hsm]
      change (1 / (2 * Real.pi) : ℝ) • (∫ γ : ℝ, twistIntegrand χ z (vertical 2 γ)) -
          (if χ = 1 then z⁻¹ else 0) -
          (-(∑ ρ ∈ Zseq n, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel z ρ) +
            (1 / (2 * Real.pi) : ℂ) * ∫ γ in useq n..vseq n, twistIntegrand χ z (vertical (1 / 4) γ)) = _
      have hsmul : ∀ w : ℂ, ((1 / (2 * Real.pi) : ℝ) • w) = (1 / (2 * (Real.pi : ℂ))) * w := fun w => by
        rw [Complex.real_smul]; push_cast; rfl
      simp_rw [hsmul]
      have hrearr :
          ((1 / (2 * (Real.pi : ℂ)) * (∫ γ : ℝ, twistIntegrand χ z (vertical 2 γ))) - (if χ = 1 then z⁻¹ else 0)) -
            (-(∑ ρ ∈ Zseq n, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel z ρ) +
              1 / (2 * (Real.pi : ℂ)) * (∫ γ in useq n..vseq n, twistIntegrand χ z (vertical (1 / 4) γ))) =
          (1 / (2 * (Real.pi : ℂ)) * (∫ γ : ℝ, twistIntegrand χ z (vertical 2 γ))) -
            (1 / (2 * (Real.pi : ℂ)) * (∫ γ in useq n..vseq n, twistIntegrand χ z (vertical (1 / 4) γ))) -
            ((if χ = 1 then z⁻¹ else 0) - ∑ ρ ∈ Zseq n, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel z ρ) := by ring
      rw [hrearr, ← hdiv]
      field_simp [hden, I_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      ring
    have hsub_lim : Tendsto (fun n => E (uParam N U t) - G n t) atTop (𝓝 0) := by
      simp_rw [hdiff_eq]
      have hH1 := (hH_lim useq (fun _ => Or.inl rfl)).sub (hH_lim vseq (fun _ => Or.inr rfl))
      have hH2 := hH1.const_mul (1 / (2 * (Real.pi : ℂ) * I))
      simpa only [sub_zero, mul_zero] using hR_lim.sub hH2
    have heq : (fun n => G n t) = (fun n => E (uParam N U t) - (E (uParam N U t) - G n t)) := by
      ext n; ring
    rw [heq]
    simpa only [sub_zero] using tendsto_const_nhds.sub hsub_lim
  -- Step 2: Uniform L2 bound on ∫_{-1/2}^{3/2} bump(t) * (U * jacT T t) * ‖G n t‖^2 dt
  set LqT := Real.log ((q : ℝ) * (2 + T)) + 2
  have hLqT_le : LqT ≤ 4 * Real.log (3 * N) := by
    have hlog3N : 1 ≤ Real.log (3 * N) := by
      have : Real.exp 1 ≤ 3 * N := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (3 * N) := Real.log_le_log (Real.exp_pos 1) this
    have hprod_le : (q : ℝ) * (2 + T) ≤ (3 * N) ^ 2 := by
      have hTle : T ≤ N := by dsimp only [T]; nlinarith
      nlinarith [hqN, hN]
    have hlog_le : Real.log ((q : ℝ) * (2 + T)) ≤ 2 * Real.log (3 * N) := by
      calc Real.log ((q : ℝ) * (2 + T))
          ≤ Real.log ((3 * N) ^ 2) := Real.log_le_log (by positivity) hprod_le
        _ = 2 * Real.log (3 * N) := by rw [Real.log_pow]; ring
    dsimp only [LqT]; linarith
  have hlog4_le : Real.log ((q : ℝ) * 4) + 2 ≤ 4 * Real.log (3 * N) := by
    have hlog3N : 1 ≤ Real.log (3 * N) := by
      have : Real.exp 1 ≤ 3 * N := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (3 * N) := Real.log_le_log (Real.exp_pos 1) this
    have hprod_le : (q : ℝ) * 4 ≤ (3 * N) ^ 2 := by nlinarith [hqN, hN]
    have hlog_le : Real.log ((q : ℝ) * 4) ≤ 2 * Real.log (3 * N) := by
      calc Real.log ((q : ℝ) * 4)
          ≤ Real.log ((3 * N) ^ 2) := Real.log_le_log (by positivity) hprod_le
        _ = 2 * Real.log (3 * N) := by rw [Real.log_pow]; ring
    linarith
  have hG_unif : ∀ n : ℕ,
      ∫⁻ t in Set.Ioc (-1 / 2 : ℝ) (3 / 2 : ℝ),
        ENNReal.ofReal (bump t * (U * jacT T t) * ‖G n t‖ ^ 2) ≤
      ENNReal.ofReal (10 ^ 21 * (1 + leftGammaConst ^ 2) * T * (Real.log (3 * N)) ^ 2) := by
    intro n
    let Zneg := (Zseq n).filter (fun ρ => ρ.im ≤ 0)
    let Zpos := (Zseq n).filter (fun ρ => 0 < ρ.im)
    have hZ_split : ∀ t : ℝ,
        ∑ ρ ∈ Zseq n, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ =
        (∑ ρ ∈ Zneg, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ) +
        (∑ ρ ∈ Zpos, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ) := by
      intro t
      have hdisj : Disjoint Zneg Zpos := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by linarith)
      have hunion : Zneg ∪ Zpos = Zseq n := by
        ext ρ; simp only [Finset.mem_union, Finset.mem_filter, Zneg, Zpos]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases le_or_gt ρ.im 0 with h1 | h1
          · exact Or.inl ⟨h, h1⟩
          · exact Or.inr ⟨h, h1⟩
      rw [← Finset.sum_union hdisj, hunion]
    have hL_split : ∀ t : ℝ,
        ∫ γ in useq n..vseq n, twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ) =
        (∫ γ in useq n..(0 : ℝ), twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)) +
        (∫ γ in (0 : ℝ)..vseq n, twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)) := by
      intro t
      have hint_iv : ∀ a b : ℝ, a ≤ b →
          IntervalIntegrable (fun γ => twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)) volume a b := by
        intro a b hab
        have hre : 0 < (wLine N (uParam N U t)).re := by rw [wLine_re]; positivity
        let z := wLine N (uParam N U t)
        have hv_c : Continuous (fun γ : ℝ => vertical (1 / 4) γ) := by
          unfold vertical; exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        have hL_c : Continuous (fun γ : ℝ => χ.LFunction (vertical (1 / 4) γ)) := by
          rw [continuous_iff_continuousAt]; intro γ
          have hne1 : vertical (1 / 4) γ ≠ 1 := by intro h; have := congrArg Complex.re h; simp [vertical] at this
          exact ContinuousAt.comp (g := χ.LFunction) (f := vertical (1 / 4))
            (DirichletCharacter.differentiableAt_LFunction χ _ (Or.inl hne1)).continuousAt hv_c.continuousAt
        have hG_c : Continuous (fun γ : ℝ => gammaKernel z (vertical (1 / 4) γ)) := by
          rw [continuous_iff_continuousAt]; intro γ
          have hs : 0 < (vertical (1 / 4) γ).re := by simp [vertical]
          exact ContinuousAt.comp (g := gammaKernel z) (f := vertical (1 / 4))
            (gammaKernel_analyticAt hre hs).continuousAt hv_c.continuousAt
        have hmeas : Measurable (fun γ : ℝ => twistIntegrand χ z (vertical (1 / 4) γ)) := by
          unfold twistIntegrand logDeriv
          exact ((((measurable_deriv χ.LFunction).comp hv_c.measurable).div hL_c.measurable).neg).mul hG_c.measurable
        -- Bounded on [a, b]
        have hB : ∃ M : ℝ, ∀ γ ∈ Set.Icc a b, ‖twistIntegrand χ z (vertical (1 / 4) γ)‖ ≤ M := by
          obtain ⟨B₀, hB₀, hker⟩ := gammaKernel_strip_bound hre
          refine ⟨contourLogDerivBound * Real.log ((q : ℝ) * (2 + max |a| |b|)) * (B₀ * (3 + max |a| |b|) ^ 2), ?_⟩
          intro γ hγ
          have habs : |γ| ≤ max |a| |b| := by
            rw [abs_le]; constructor <;> linarith [le_max_left |a| |b|, le_max_right |a| |b|,
              neg_le_abs a, le_abs_self b, hγ.1, hγ.2]
          let s := vertical (1 / 4) γ
          have hre_s : s.re = 1 / 4 := by simp [s, vertical]
          have him_s : s.im = γ := by simp [s, vertical]
          have h1 := primitive_logDeriv_left χ hprim s hre_s hGRH
          rw [him_s] at h1
          have h1' : ‖logDeriv χ.LFunction s‖ ≤ contourLogDerivBound * Real.log ((q : ℝ) * (2 + max |a| |b|)) :=
            h1.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by nlinarith [hq1, habs])) contourLogDerivBound_pos.le)
          have h2 := hker s (by linarith) (by linarith)
          rw [him_s] at h2
          have h2' : ‖gammaKernel z s‖ ≤ B₀ * (3 + max |a| |b|) ^ 2 := by
            have he1 : Real.exp (-(z.re / ‖z‖) * |γ|) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by
                have hz_nn : 0 ≤ z.re / ‖z‖ := by positivity
                nlinarith [abs_nonneg γ])
            have hp : (3 + |γ|) ^ 2 ≤ (3 + max |a| |b|) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 2
            calc ‖gammaKernel z s‖ ≤ B₀ * (3 + |γ|) ^ 2 * 1 :=
                  h2.trans (mul_le_mul_of_nonneg_left he1 (by positivity))
              _ ≤ B₀ * (3 + max |a| |b|) ^ 2 := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hp hB₀.le
          change ‖-logDeriv χ.LFunction s * gammaKernel z s‖ ≤ _
          rw [norm_mul, norm_neg]
          exact mul_le_mul h1' h2' (norm_nonneg _) (mul_nonneg contourLogDerivBound_pos.le
            (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (by linarith [le_max_left |a| |b|, abs_nonneg a]))))
        obtain ⟨M, hM⟩ := hB
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
        exact (IntegrableOn.of_bound (by simp) hmeas.aestronglyMeasurable M
          (ae_restrict_of_forall_mem measurableSet_Icc hM))
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hint_iv (useq n) 0 (hu_neg n).le) (hint_iv 0 (vseq n) (hv_pos n).le)).symm
    -- Pointwise 4-term bound for every t ∈ [-1/2, 3/2]
    let f1 : ℝ → ℝ := fun t =>
      8 * (bump t * (U * jacT T t) * Real.exp t *
        ‖∑ ρ ∈ Zneg, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ‖ ^ 2)
    let f2 : ℝ → ℝ := fun t =>
      8 * (bump t * (U * jacT T t) * Real.exp (t / 2) *
        ‖∫ γ in useq n..(0 : ℝ), twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)‖ ^ 2)
    let C3 : ℝ := 4 * 28 * (10 ^ 5) ^ 2 * (Real.log ((q : ℝ) * 4) + 2) ^ 2 +
      4 * 28 * (4 * leftGammaConst) ^ 2 * (Real.log ((q : ℝ) * 4) + 2) ^ 2
    have hpt : ∀ t ∈ Set.Ioc (-1 / 2 : ℝ) (3 / 2 : ℝ),
        bump t * (U * jacT T t) * ‖G n t‖ ^ 2 ≤ f1 t + f2 t + C3 := by
      intro t ht
      have ht1 : -1 / 2 ≤ t := ht.1.le
      have ht2 : t ≤ 3 / 2 := ht.2
      have hjac_nn : 0 ≤ jacT T t := by unfold jacT; have := one_sub_xScale_sq_ge hT ht1 ht2; positivity
      have hjac_le : jacT T t ≤ 7 := by
        unfold jacT
        have h1 := one_sub_xScale_sq_ge hT ht1 ht2
        have het : Real.exp t ≤ 6 := by
          have h12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have := Real.add_one_le_exp (-1 / 2 : ℝ)
            have hinv : Real.exp (1 / 2 : ℝ) = (Real.exp (-1 / 2 : ℝ))⁻¹ := by rw [← Real.exp_neg]; ring_nf
            rw [hinv, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
          have h32' : Real.exp (3 / 2 : ℝ) = Real.exp 1 * Real.exp (1 / 2 : ℝ) := by rw [← Real.exp_add]; norm_num
          have : Real.exp (3 / 2 : ℝ) ≤ 6 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 : ℝ), Real.exp_pos (1 / 2 : ℝ)]
          exact (Real.exp_le_exp.mpr ht2).trans this
        have hsq : 9 / 10 ≤ Real.sqrt (1 - (xScale T t) ^ 2) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        rw [div_le_iff₀ (by linarith)]; linarith
      have het_ge : 1 / 2 ≤ Real.exp t := by
        have h1 : Real.exp (-1 / 2 : ℝ) ≤ Real.exp t := Real.exp_le_exp.mpr ht1
        have h2 : 1 / 2 ≤ Real.exp (-1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
        linarith
      have het2_ge : 1 / 2 ≤ Real.exp (t / 2) := by
        have h1 : Real.exp (-1 / 4 : ℝ) ≤ Real.exp (t / 2) := Real.exp_le_exp.mpr (by linarith)
        have h2 : 1 / 2 ≤ Real.exp (-1 / 4 : ℝ) := by linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
        linarith
      have hG_rew : G n t =
          (-(∑ ρ ∈ Zneg, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ)) +
          (-(∑ ρ ∈ Zpos, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ)) +
          ((1 / (2 * Real.pi) : ℂ) * ∫ γ in useq n..(0 : ℝ), twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)) +
          ((1 / (2 * Real.pi) : ℂ) * ∫ γ in (0 : ℝ)..vseq n, twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)) := by
        dsimp only [G]; rw [hZ_split t, hL_split t]; ring
      have h4 := norm_sq_four_add_le
        (-(∑ ρ ∈ Zneg, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ))
        (-(∑ ρ ∈ Zpos, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ))
        ((1 / (2 * Real.pi) : ℂ) * ∫ γ in useq n..(0 : ℝ), twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ))
        ((1 / (2 * Real.pi) : ℂ) * ∫ γ in (0 : ℝ)..vseq n, twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ))
      rw [← hG_rew] at h4
      have h2pi_le1 : ‖(1 / (2 * (Real.pi : ℂ)))‖ ≤ 1 := by
        rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, div_le_one (by positivity)]
        linarith [Real.pi_gt_three]
      simp only [norm_neg, norm_mul] at h4
      have hbd_Zpos := zero_sum_pos_pointwise χ hprim hGRH hN hU0 hT ht1 ht2 Zpos
        (fun ρ hρ => by
          have hm := Finset.mem_filter.mp hρ
          have hz := (hZseq n ρ).mp hm.1
          exact ⟨hz.1, hz.2.1, hz.2.2.2.2, hm.2⟩)
      have hbd_Lpos := left_edge_pos_pointwise χ hprim hGRH hN hU0 hT ht1 ht2 (hv_pos n).le
      have hwt_nn : 0 ≤ bump t * (U * jacT T t) := mul_nonneg (bump_nonneg t) (mul_nonneg hU0.le hjac_nn)
      have hwt_le : bump t * (U * jacT T t) ≤ 28 * U := by
        have hbj : bump t * jacT T t ≤ 28 := by
          have := mul_le_mul (bump_le_four t) hjac_le hjac_nn (by norm_num); linarith
        nlinarith [mul_le_mul_of_nonneg_right hbj hU0.le]
      have hU_cancel1 : U * ((2 * Real.pi * U * Real.exp t) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one (by positivity)]
        have h1 : 1 ≤ 2 * Real.pi * Real.exp t := by nlinarith [Real.pi_gt_three, het_ge]
        nlinarith [hU0]
      have hU_cancel2 : U * ((2 * Real.pi * U * Real.exp t) ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
        have hge1 : 1 ≤ 2 * Real.pi * Real.exp t := by nlinarith [Real.pi_gt_three, het_ge]
        have hr1 : (2 * Real.pi * U * Real.exp t) ^ (-(1 / 2 : ℝ)) ≤ U ^ (-(1 / 2 : ℝ)) := by
          have : U ≤ 2 * Real.pi * U * Real.exp t := by nlinarith [hge1, hU0]
          exact Real.rpow_le_rpow_of_nonpos hU0 this (by norm_num)
        have hU12 : U * U ^ (-(1 / 2 : ℝ)) = U ^ (1 / 2 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one U]
          rw [← Real.rpow_add hU0]; norm_num
        calc U * (2 * Real.pi * U * Real.exp t) ^ (-(1 / 2 : ℝ))
            ≤ U * U ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hr1 hU0.le
          _ = U ^ (1 / 2 : ℝ) := hU12
          _ ≤ 1 := Real.rpow_le_one hU0.le (by linarith) (by norm_num)
      have ht_Zneg : 4 * (bump t * (U * jacT T t)) *
          ‖∑ ρ ∈ Zneg, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ‖ ^ 2 ≤ f1 t := by
        dsimp only [f1]
        have h1 : bump t * (U * jacT T t) ≤ 2 * (bump t * (U * jacT T t) * Real.exp t) := by
          nlinarith [mul_le_mul_of_nonneg_left het_ge hwt_nn]
        have := mul_le_mul_of_nonneg_right h1
          (sq_nonneg ‖∑ ρ ∈ Zneg, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ‖)
        linarith
      have ht_Lneg : 4 * (bump t * (U * jacT T t)) *
          (‖(1 / (2 * (Real.pi : ℂ)))‖ * ‖∫ γ in useq n..(0 : ℝ), twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)‖) ^ 2 ≤ f2 t := by
        dsimp only [f2]
        have hsq1 : (‖(1 / (2 * (Real.pi : ℂ)))‖ * ‖∫ γ in useq n..(0 : ℝ), twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)‖) ^ 2 ≤
            ‖∫ γ in useq n..(0 : ℝ), twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)‖ ^ 2 := by
          rw [mul_pow]
          have : ‖(1 / (2 * (Real.pi : ℂ)))‖ ^ 2 ≤ 1 := by
            calc _ ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2pi_le1 2
              _ = 1 := one_pow 2
          exact mul_le_of_le_one_left (sq_nonneg _) this
        have h1 : bump t * (U * jacT T t) ≤ 2 * (bump t * (U * jacT T t) * Real.exp (t / 2)) := by
          nlinarith [mul_le_mul_of_nonneg_left het2_ge hwt_nn]
        have h2 := mul_le_mul h1 hsq1 (sq_nonneg _) (by positivity)
        linarith
      have ht_Zpos : 4 * (bump t * (U * jacT T t)) *
          ‖∑ ρ ∈ Zpos, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ‖ ^ 2 ≤
          4 * 28 * (10 ^ 5) ^ 2 * (Real.log ((q : ℝ) * 4) + 2) ^ 2 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hbd_Zpos 2
        have h1 := mul_le_mul hwt_le hsq (sq_nonneg _) (by positivity)
        have h2 : 28 * U * (10 ^ 5 * (2 * Real.pi * U * Real.exp t) ^ (-(1 / 2 : ℝ)) * (Real.log ((q : ℝ) * 4) + 2)) ^ 2 =
            28 * (10 ^ 5) ^ 2 * (Real.log ((q : ℝ) * 4) + 2) ^ 2 * (U * ((2 * Real.pi * U * Real.exp t) ^ (-(1 / 2 : ℝ))) ^ 2) := by ring
        rw [h2] at h1
        have h3 := mul_le_of_le_one_right (show 0 ≤ 28 * (10 ^ 5) ^ 2 * (Real.log ((q : ℝ) * 4) + 2) ^ 2 by positivity) hU_cancel1
        linarith [h1.trans h3]
      have ht_Lpos : 4 * (bump t * (U * jacT T t)) *
          (‖(1 / (2 * (Real.pi : ℂ)))‖ * ‖∫ γ in (0 : ℝ)..vseq n, twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)‖) ^ 2 ≤
          4 * 28 * (4 * leftGammaConst) ^ 2 * (Real.log ((q : ℝ) * 4) + 2) ^ 2 := by
        have hsq1 : (‖(1 / (2 * (Real.pi : ℂ)))‖ * ‖∫ γ in (0 : ℝ)..vseq n, twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)‖) ^ 2 ≤
            ‖∫ γ in (0 : ℝ)..vseq n, twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)‖ ^ 2 := by
          rw [mul_pow]
          have : ‖(1 / (2 * (Real.pi : ℂ)))‖ ^ 2 ≤ 1 := by
            calc _ ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2pi_le1 2
              _ = 1 := one_pow 2
          exact mul_le_of_le_one_left (sq_nonneg _) this
        have hsq2 := pow_le_pow_left₀ (norm_nonneg _) hbd_Lpos 2
        have h1 := mul_le_mul hwt_le (hsq1.trans hsq2) (sq_nonneg _) (by positivity)
        have h2 : 28 * U * (4 * leftGammaConst * (2 * Real.pi * U * Real.exp t) ^ (-(1 / 4 : ℝ)) * (Real.log ((q : ℝ) * 4) + 2)) ^ 2 =
            28 * (4 * leftGammaConst) ^ 2 * (Real.log ((q : ℝ) * 4) + 2) ^ 2 * (U * ((2 * Real.pi * U * Real.exp t) ^ (-(1 / 4 : ℝ))) ^ 2) := by ring
        rw [h2] at h1
        have h3 := mul_le_of_le_one_right (show 0 ≤ 28 * (4 * leftGammaConst) ^ 2 * (Real.log ((q : ℝ) * 4) + 2) ^ 2 by positivity) hU_cancel2
        linarith [h1.trans h3]
      have hmul4 := mul_le_mul_of_nonneg_left h4 hwt_nn
      dsimp only [C3]
      linarith
    -- Integrate hpt on Ioc (-1/2) (3/2) using ENNReal.ofReal
    have hf1_int : ∫ t in (-1 / 2 : ℝ)..(3 / 2 : ℝ), f1 t ≤ 8 * (10 ^ 18 * T * LqT ^ 2) := by
      dsimp only [f1]
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (zero_sum_neg_dyadic_l2 χ hprim hGRH hN hU0 hT Zneg
        (fun ρ hρ => by
          have hm := Finset.mem_filter.mp hρ
          have hz := (hZseq n ρ).mp hm.1
          exact ⟨hz.1, hz.2.1, hz.2.2.2.2, hm.2⟩)) (by norm_num)
    have hf2_int : ∫ t in (-1 / 2 : ℝ)..(3 / 2 : ℝ), f2 t ≤ 8 * (10 ^ 13 * leftGammaConst ^ 2 * T * LqT ^ 2) := by
      dsimp only [f2]
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (left_edge_neg_dyadic_l2 χ hprim hGRH hN hU0 hU1 hT (hu_neg n).le) (by norm_num)
    have hC3_bd : 2 * C3 ≤ 10 ^ 15 * (1 + leftGammaConst ^ 2) * T * (Real.log (3 * N)) ^ 2 := by
      have hlog4_sq : (Real.log ((q : ℝ) * 4) + 2) ^ 2 ≤ 16 * (Real.log (3 * N)) ^ 2 := by
        have hnn : 0 ≤ Real.log ((q : ℝ) * 4) + 2 := by
          have := Real.log_nonneg (by nlinarith [hq1] : 1 ≤ (q : ℝ) * 4); linarith
        have := pow_le_pow_left₀ hnn hlog4_le 2
        linarith [show (4 * Real.log (3 * N)) ^ 2 = 16 * (Real.log (3 * N)) ^ 2 by ring]
      have hC3_le : 2 * C3 ≤ (2 * 4 * 28 * (10 ^ 5) ^ 2 + 2 * 4 * 28 * 16 * leftGammaConst ^ 2) *
          (16 * (Real.log (3 * N)) ^ 2) := by
        dsimp only [C3]
        have hrew : 2 * (4 * 28 * (10 ^ 5) ^ 2 * (Real.log ((q : ℝ) * 4) + 2) ^ 2 +
            4 * 28 * (4 * leftGammaConst) ^ 2 * (Real.log ((q : ℝ) * 4) + 2) ^ 2) =
            (2 * 4 * 28 * (10 ^ 5) ^ 2 + 2 * 4 * 28 * 16 * leftGammaConst ^ 2) * (Real.log ((q : ℝ) * 4) + 2) ^ 2 := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hlog4_sq (by positivity)
      refine hC3_le.trans ?_
      have h1 : (2 * 4 * 28 * (10 ^ 5) ^ 2 + 2 * 4 * 28 * 16 * leftGammaConst ^ 2) * 16 ≤
          10 ^ 15 * (1 + leftGammaConst ^ 2) := by nlinarith [sq_nonneg leftGammaConst]
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.log (3 * N)))
      have h3 := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 10 ^ 15 * (1 + leftGammaConst ^ 2) * (Real.log (3 * N)) ^ 2)
      linarith
    -- Convert lintegral bound via ofReal_integral_eq_lintegral_ofReal
    have hf1_nn : ∀ t ∈ Set.Ioc (-1 / 2 : ℝ) (3 / 2 : ℝ), 0 ≤ f1 t := fun t ht => by
      dsimp only [f1]; unfold jacT; have := one_sub_xScale_sq_ge hT ht.1.le ht.2
      exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (bump_nonneg t) (mul_nonneg hU0.le (by positivity))) (Real.exp_pos _).le) (sq_nonneg _))
    have hf2_nn : ∀ t ∈ Set.Ioc (-1 / 2 : ℝ) (3 / 2 : ℝ), 0 ≤ f2 t := fun t ht => by
      dsimp only [f2]; unfold jacT; have := one_sub_xScale_sq_ge hT ht.1.le ht.2
      exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (bump_nonneg t) (mul_nonneg hU0.le (by positivity))) (Real.exp_pos _).le) (sq_nonneg _))
    have hf1_intable : IntegrableOn f1 (Set.Ioc (-1 / 2 : ℝ) (3 / 2 : ℝ)) volume := by
      have hcont : ContinuousOn f1 (Set.Icc (-1 / 2) (3 / 2)) := by
        intro t ht
        have hbump_c : ContinuousAt bump t := (hasDerivAt_bump t).continuousAt
        have hjac_c : ContinuousAt (jacT T) t := (hasDerivAt_jacT hT ht.1 ht.2).continuousAt
        have hu_c : ContinuousAt (uParam N U) t := (uParam_deriv hN0 hU0 hT ht.1 ht.2).continuousAt
        have hw_c : ContinuousAt (fun s => wLine N (uParam N U s)) t :=
          (continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).continuousAt.comp hu_c
        have hsum_c : ContinuousAt (fun s => ∑ ρ ∈ Zneg, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U s)) ρ) t := by
          have hterm_c : ∀ ρ : ℂ, ContinuousAt (fun s => (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U s)) ρ) t := by
            intro ρ
            have hre_w : 0 < (wLine N (uParam N U t)).re := by rw [wLine_re]; positivity
            have hslit : wLine N (uParam N U t) ∈ Complex.slitPlane := Or.inl hre_w
            unfold gammaKernel
            exact continuousAt_const.mul (continuousAt_const.mul (ContinuousAt.cpow hw_c continuousAt_const hslit))
          induction Zneg using Finset.induction_on with
          | empty => simpa using continuousAt_const
          | insert ρ s hρ ih =>
            simp_rw [Finset.sum_insert hρ]
            exact (hterm_c ρ).add ih
        exact (continuousAt_const.mul ((((hbump_c.mul (continuousAt_const.mul hjac_c)).mul
          Real.continuous_exp.continuousAt).mul (hsum_c.norm.pow 2)))).continuousWithinAt
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hf1_lin : ∫⁻ t in Set.Ioc (-1 / 2 : ℝ) (3 / 2 : ℝ), ENNReal.ofReal (f1 t) ≤
        ENNReal.ofReal (8 * (10 ^ 18 * T * LqT ^ 2)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hf1_intable (ae_restrict_of_forall_mem measurableSet_Ioc hf1_nn)]
      rw [← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 3 / 2)]
      exact ENNReal.ofReal_le_ofReal hf1_int
    have hLneg_meas : StronglyMeasurable (fun t : ℝ =>
        ∫ γ in useq n..(0 : ℝ), twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)) := by
      simp_rw [intervalIntegral.integral_of_le (hu_neg n).le]
      have hpair : Measurable (fun p : ℝ × ℝ =>
          twistIntegrand χ (wLine N (uParam N U p.1)) (vertical (1 / 4) p.2)) := by
        unfold twistIntegrand gammaKernel logDeriv
        have hv_c : Continuous (fun γ : ℝ => vertical (1 / 4) γ) := by
          unfold vertical; exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        have hL_c : Continuous (fun γ : ℝ => χ.LFunction (vertical (1 / 4) γ)) := by
          rw [continuous_iff_continuousAt]; intro γ
          have hne1 : vertical (1 / 4) γ ≠ 1 := by intro h; have := congrArg Complex.re h; simp [vertical] at this
          exact ContinuousAt.comp (g := χ.LFunction) (f := vertical (1 / 4))
            (DirichletCharacter.differentiableAt_LFunction χ _ (Or.inl hne1)).continuousAt hv_c.continuousAt
        have hG_c : Continuous (fun γ : ℝ => Complex.Gamma (vertical (1 / 4) γ)) := by
          rw [continuous_iff_continuousAt]; intro γ
          have hne : ∀ m : ℕ, vertical (1 / 4) γ ≠ -(m : ℂ) := by
            intro m h; have := congrArg Complex.re h; simp [vertical] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
          exact ContinuousAt.comp (g := Complex.Gamma) (f := vertical (1 / 4))
            (Complex.differentiableAt_Gamma _ hne).continuousAt hv_c.continuousAt
        have hld_m : Measurable (fun p : ℝ × ℝ => -((deriv χ.LFunction (vertical (1 / 4) p.2)) / χ.LFunction (vertical (1 / 4) p.2))) :=
          ((((measurable_deriv χ.LFunction).comp hv_c.measurable).div hL_c.measurable).neg).comp measurable_snd
        have hgam_m : Measurable (fun p : ℝ × ℝ => Complex.Gamma (vertical (1 / 4) p.2)) :=
          hG_c.measurable.comp measurable_snd
        have hu_m : Measurable (uParam N U) := by
          unfold uParam xScale
          exact (measurable_const.mul Real.continuous_exp.measurable).mul
            (Real.continuous_sqrt.measurable.comp (measurable_const.sub
              ((measurable_const.div (measurable_const.mul Real.continuous_exp.measurable)).pow_const 2)))
        have hw_m : Measurable (fun p : ℝ × ℝ => wLine N (uParam N U p.1)) := by
          unfold wLine
          exact measurable_const.sub
            ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hu_m.comp measurable_fst))).mul measurable_const)
        have hcp_m : Measurable (fun p : ℝ × ℝ => (wLine N (uParam N U p.1)) ^ (-(vertical (1 / 4) p.2))) :=
          hw_m.pow (hv_c.measurable.neg.comp measurable_snd)
        exact hld_m.mul (hgam_m.mul hcp_m)
      exact hpair.stronglyMeasurable.integral_prod_right'
    have hf2_lin : ∫⁻ t in Set.Ioc (-1 / 2 : ℝ) (3 / 2 : ℝ), ENNReal.ofReal (f2 t) ≤
        ENNReal.ofReal (8 * (10 ^ 13 * leftGammaConst ^ 2 * T * LqT ^ 2)) := by
      have hf2_intable : IntegrableOn f2 (Set.Ioc (-1 / 2 : ℝ) (3 / 2 : ℝ)) volume := by
        have hx_m : Measurable (xScale T) := by
          unfold xScale; exact measurable_const.div (measurable_const.mul Real.continuous_exp.measurable)
        have hjac_m : Measurable (jacT T) := by
          unfold jacT
          exact Real.continuous_exp.measurable.div
            (Real.continuous_sqrt.measurable.comp (measurable_const.sub (hx_m.pow_const 2)))
        have hbump_m : Measurable bump := by
          unfold bump
          exact measurable_const.mul ((Real.continuous_sin.measurable.comp
            (measurable_const.mul (measurable_id.add measurable_const))).pow_const 4)
        have hf2_m : Measurable f2 := by
          dsimp only [f2]
          exact measurable_const.mul (((hbump_m.mul (measurable_const.mul hjac_m)).mul
            (Real.continuous_exp.measurable.comp (measurable_id.div_const 2))).mul
              (hLneg_meas.measurable.norm.pow_const 2))
        -- Bound f2 on Ioc (-1/2) (3/2) via gamma_left_edge or simple direct bound
        let B₀ := Real.Gamma (1 / 4) / Real.Gamma (1 / 2) * Real.sqrt (2 * Real.pi)
        have hB₀ : 0 ≤ B₀ := by
          dsimp only [B₀]
          positivity [Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
            Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hC_nn : 0 ≤ leftGammaConst := mul_nonneg contourLogDerivBound_pos.le hB₀
        let M₂ : ℝ := 8 * (4 * (U * 7) * Real.exp 1 *
          ((-useq n) * (leftGammaConst * Real.log ((q : ℝ) * (2 + (-useq n))) *
            (2 * Real.pi * U * Real.exp (-1 / 2)) ^ (-(1 / 4 : ℝ)) * Real.exp ((-useq n) * Real.pi / 2))) ^ 2)
        refine IntegrableOn.of_bound (by simp) hf2_m.aestronglyMeasurable M₂ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht1 : -1 / 2 ≤ t := ht.1.le
        have ht2 : t ≤ 3 / 2 := ht.2
        rw [Real.norm_eq_abs, abs_of_nonneg (hf2_nn t ht)]
        have hjac_nn : 0 ≤ jacT T t := by unfold jacT; have := one_sub_xScale_sq_ge hT ht1 ht2; positivity
        have hjac_le : jacT T t ≤ 7 := by
          unfold jacT
          have h1 := one_sub_xScale_sq_ge hT ht1 ht2
          have het : Real.exp t ≤ 6 := by
            have h12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
              have := Real.add_one_le_exp (-1 / 2 : ℝ)
              have hinv : Real.exp (1 / 2 : ℝ) = (Real.exp (-1 / 2 : ℝ))⁻¹ := by rw [← Real.exp_neg]; ring_nf
              rw [hinv, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
            have h32' : Real.exp (3 / 2 : ℝ) = Real.exp 1 * Real.exp (1 / 2 : ℝ) := by rw [← Real.exp_add]; norm_num
            have : Real.exp (3 / 2 : ℝ) ≤ 6 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 : ℝ), Real.exp_pos (1 / 2 : ℝ)]
            exact (Real.exp_le_exp.mpr ht2).trans this
          have hsq : 9 / 10 ≤ Real.sqrt (1 - (xScale T t) ^ 2) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
          rw [div_le_iff₀ (by linarith)]; linarith
        have hint_bd : ‖∫ γ in useq n..(0 : ℝ), twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)‖ ≤
            (-useq n) * (leftGammaConst * Real.log ((q : ℝ) * (2 + (-useq n))) *
              (2 * Real.pi * U * Real.exp (-1 / 2)) ^ (-(1 / 4 : ℝ)) * Real.exp ((-useq n) * Real.pi / 2)) := by
          have hpt_γ : ∀ γ ∈ Set.uIoc (useq n) 0,
              ‖twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)‖ ≤
                leftGammaConst * Real.log ((q : ℝ) * (2 + (-useq n))) *
                  (2 * Real.pi * U * Real.exp (-1 / 2)) ^ (-(1 / 4 : ℝ)) * Real.exp ((-useq n) * Real.pi / 2) := by
            intro γ hγ
            rw [Set.uIoc_of_le (hu_neg n).le] at hγ
            have hγ0 : γ ≤ 0 := hγ.2
            have habs_γ : |γ| = -γ := abs_of_nonpos hγ0
            have habs_le : -γ ≤ -useq n := by linarith [hγ.1]
            let s := vertical (1 / 4) γ
            have hre : s.re = 1 / 4 := by simp [s, vertical]
            have him : s.im = γ := by simp [s, vertical]
            have h1 := primitive_logDeriv_left χ hprim s hre hGRH
            rw [him, habs_γ] at h1
            have h2 := gamma_quarter_decay hre
            rw [him, habs_γ] at h2
            have hcp : ‖(wLine N (uParam N U t)) ^ (-s)‖ ≤
                (2 * Real.pi * U * Real.exp (-1 / 2)) ^ (-(1 / 4 : ℝ)) * Real.exp ((-useq n) * Real.pi / 2) := by
              have hs_eq : s = ((1 / 4 : ℝ) : ℂ) + (γ : ℂ) * I := rfl
              rw [hs_eq, wLine_uParam_cpow_neg hN0 hU0 hT ht1 ht2, norm_mul,
                Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (by positivity)]
              have hpow_eq : (2 * Real.pi * U) ^ (-(1 / 4 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * t) =
                  (2 * Real.pi * U * Real.exp t) ^ (-(1 / 4 : ℝ)) := by
                rw [Real.mul_rpow (by positivity) (Real.exp_pos t).le, ← Real.exp_mul]; congr 2; ring
              rw [hpow_eq]
              have hr_le : (2 * Real.pi * U * Real.exp t) ^ (-(1 / 4 : ℝ)) ≤
                  (2 * Real.pi * U * Real.exp (-1 / 2)) ^ (-(1 / 4 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity)
                  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht1) (by positivity)) (by norm_num)
              have hy0 : 0 ≤ yDamp T t := by
                have h1 := yDamp_ge hT ht1 ht2
                have h2 : 0 < 1 / (32 * T) := by positivity
                linarith
              have he_le : Real.exp (-γ * (Real.pi / 2 - yDamp T t)) ≤ Real.exp ((-useq n) * Real.pi / 2) := by
                apply Real.exp_le_exp.mpr
                nlinarith [hy0, hγ0, habs_le, Real.pi_pos]
              exact mul_le_mul hr_le he_le (Real.exp_pos _).le (by positivity)
            change ‖-logDeriv χ.LFunction s * (Complex.Gamma s * (wLine N (uParam N U t)) ^ (-s))‖ ≤ _
            rw [norm_mul, norm_neg, norm_mul]
            have hlog_le' : Real.log ((q : ℝ) * (2 + -γ)) ≤ Real.log ((q : ℝ) * (2 + -useq n)) :=
              Real.log_le_log (by positivity [show 0 ≤ -γ by linarith]) (by nlinarith [hq1, habs_le])
            have he1 : Real.exp (-Real.pi * (-γ) / 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, hγ0])
            have h2' : ‖Complex.Gamma s‖ ≤ B₀ := h2.trans (mul_le_of_le_one_right hB₀ he1)
            have h1' : ‖logDeriv χ.LFunction s‖ ≤ contourLogDerivBound * Real.log ((q : ℝ) * (2 + -useq n)) :=
              h1.trans (mul_le_mul_of_nonneg_left hlog_le' contourLogDerivBound_pos.le)
            have hlog_nn : 0 ≤ Real.log ((q : ℝ) * (2 + -useq n)) :=
              Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (by linarith [hu_neg n]))
            have hm1 := mul_le_mul h2' hcp (norm_nonneg _) hB₀
            have hm2 := mul_le_mul h1' hm1 (by positivity) (mul_nonneg contourLogDerivBound_pos.le hlog_nn)
            exact hm2.trans_eq (by dsimp only [leftGammaConst, B₀]; ring)
          have hlen := intervalIntegral.norm_integral_le_of_norm_le_const hpt_γ
          refine hlen.trans_eq ?_
          rw [zero_sub, abs_neg, abs_of_neg (hu_neg n), mul_comm]
        dsimp only [f2, M₂]
        have h1 : bump t * (U * jacT T t) * Real.exp (t / 2) ≤ 4 * (U * 7) * Real.exp 1 := by
          have ha : bump t * (U * jacT T t) ≤ 4 * (U * 7) :=
            mul_le_mul (bump_le_four t) (mul_le_mul_of_nonneg_left hjac_le hU0.le) (mul_nonneg hU0.le hjac_nn) (by norm_num)
          have hb : Real.exp (t / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
          exact mul_le_mul ha hb (Real.exp_pos _).le (by positivity)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) hint_bd 2
        exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)) (by norm_num)
      rw [← ofReal_integral_eq_lintegral_ofReal hf2_intable (ae_restrict_of_forall_mem measurableSet_Ioc hf2_nn)]
      rw [← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 3 / 2)]
      exact ENNReal.ofReal_le_ofReal hf2_int
    have hC3_lin : ∫⁻ _t in Set.Ioc (-1 / 2 : ℝ) (3 / 2 : ℝ), ENNReal.ofReal C3 = ENNReal.ofReal (2 * C3) := by
      rw [setLIntegral_const, Real.volume_Ioc, show (3 / 2 : ℝ) - (-1 / 2 : ℝ) = 2 by ring,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ C3), mul_comm]
    have hpt_lin :
        ∫⁻ t in Set.Ioc (-1 / 2 : ℝ) (3 / 2 : ℝ), ENNReal.ofReal (bump t * (U * jacT T t) * ‖G n t‖ ^ 2) ≤
        (∫⁻ t in Set.Ioc (-1 / 2 : ℝ) (3 / 2 : ℝ), ENNReal.ofReal (f1 t)) +
        (∫⁻ t in Set.Ioc (-1 / 2 : ℝ) (3 / 2 : ℝ), ENNReal.ofReal (f2 t)) +
        (∫⁻ _t in Set.Ioc (-1 / 2 : ℝ) (3 / 2 : ℝ), ENNReal.ofReal C3) := by
      have h1 : ∫⁻ t in Set.Ioc (-1 / 2 : ℝ) (3 / 2 : ℝ), ENNReal.ofReal (bump t * (U * jacT T t) * ‖G n t‖ ^ 2) ≤
          ∫⁻ t in Set.Ioc (-1 / 2 : ℝ) (3 / 2 : ℝ), (ENNReal.ofReal (f1 t) + ENNReal.ofReal (f2 t) + ENNReal.ofReal C3) := by
        apply setLIntegral_mono_ae' measurableSet_Ioc
        filter_upwards with t ht
        calc ENNReal.ofReal (bump t * (U * jacT T t) * ‖G n t‖ ^ 2)
            ≤ ENNReal.ofReal (f1 t + f2 t + C3) := ENNReal.ofReal_le_ofReal (hpt t ht)
          _ ≤ ENNReal.ofReal (f1 t + f2 t) + ENNReal.ofReal C3 := ENNReal.ofReal_add_le
          _ ≤ ENNReal.ofReal (f1 t) + ENNReal.ofReal (f2 t) + ENNReal.ofReal C3 :=
              (add_le_add ENNReal.ofReal_add_le le_rfl)
      refine h1.trans_eq ?_
      rw [lintegral_add_right _ measurable_const,
        lintegral_add_left' hf1_intable.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    have hLqT_sq : LqT ^ 2 ≤ 16 * (Real.log (3 * N)) ^ 2 := by
      have hnn : 0 ≤ LqT := by
        dsimp only [LqT]; have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (show (1 : ℝ) ≤ 2 + T by linarith)); linarith
      have := pow_le_pow_left₀ hnn hLqT_le 2
      linarith [show (4 * Real.log (3 * N)) ^ 2 = 16 * (Real.log (3 * N)) ^ 2 by ring]
    calc ∫⁻ t in Set.Ioc (-1 / 2 : ℝ) (3 / 2 : ℝ), ENNReal.ofReal (bump t * (U * jacT T t) * ‖G n t‖ ^ 2)
        ≤ ENNReal.ofReal (8 * (10 ^ 18 * T * LqT ^ 2)) +
          ENNReal.ofReal (8 * (10 ^ 13 * leftGammaConst ^ 2 * T * LqT ^ 2)) +
          ENNReal.ofReal (2 * C3) := by
            rw [← hC3_lin]; exact hpt_lin.trans (add_le_add (add_le_add hf1_lin hf2_lin) le_rfl)
      _ = ENNReal.ofReal (8 * (10 ^ 18 * T * LqT ^ 2) + 8 * (10 ^ 13 * leftGammaConst ^ 2 * T * LqT ^ 2) + 2 * C3) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (10 ^ 21 * (1 + leftGammaConst ^ 2) * T * (Real.log (3 * N)) ^ 2) := by
            apply ENNReal.ofReal_le_ofReal
            have h1 : 8 * (10 ^ 18 * T * LqT ^ 2) ≤ 128 * 10 ^ 18 * T * (Real.log (3 * N)) ^ 2 := by
              have := mul_le_mul_of_nonneg_left hLqT_sq (by positivity : 0 ≤ 8 * (10 ^ 18 * T))
              linarith
            have h2 : 8 * (10 ^ 13 * leftGammaConst ^ 2 * T * LqT ^ 2) ≤
                128 * 10 ^ 13 * leftGammaConst ^ 2 * T * (Real.log (3 * N)) ^ 2 := by
              have := mul_le_mul_of_nonneg_left hLqT_sq (by positivity : 0 ≤ 8 * (10 ^ 13 * leftGammaConst ^ 2 * T))
              linarith
            have hpos1 : 0 ≤ T * (Real.log (3 * N)) ^ 2 := by positivity
            have hpos2 : 0 ≤ leftGammaConst ^ 2 * T * (Real.log (3 * N)) ^ 2 := by positivity
            -- Wait: 128 * 10^18 = 1.28 * 10^20 > 10^20! Let's bump 10^20 to 10^21!
            linarith
  -- Step 3: Fatou's lemma + change of variables u = uParam N U t on [0, 7/10] ⊇ [U, 3/2 * U]!
  have hfatou :
      ∫⁻ t in Set.Ioc (-1 / 2 : ℝ) (3 / 2 : ℝ),
        ENNReal.ofReal (bump t * (U * jacT T t) * ‖E (uParam N U t)‖ ^ 2) ≤
      ENNReal.ofReal (10 ^ 21 * (1 + leftGammaConst ^ 2) * T * (Real.log (3 * N)) ^ 2) := by
    have hlim_eq : ∀ t : ℝ,
        ENNReal.ofReal (bump t * (U * jacT T t) * ‖E (uParam N U t)‖ ^ 2) =
        Filter.liminf (fun n => ENNReal.ofReal (bump t * (U * jacT T t) * ‖G n t‖ ^ 2)) atTop := by
      intro t
      have htend : Tendsto (fun n => ENNReal.ofReal (bump t * (U * jacT T t) * ‖G n t‖ ^ 2)) atTop
          (𝓝 (ENNReal.ofReal (bump t * (U * jacT T t) * ‖E (uParam N U t)‖ ^ 2))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul (((hG_tendsto t).norm).pow 2))
      exact htend.liminf_eq.symm
    simp_rw [hlim_eq]
    have hG_aem : ∀ n : ℕ, AEMeasurable (fun t => ENNReal.ofReal (bump t * (U * jacT T t) * ‖G n t‖ ^ 2))
        (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (3 / 2 : ℝ))) := by
      intro n
      have hx_m : Measurable (xScale T) := by unfold xScale; exact measurable_const.div (measurable_const.mul Real.continuous_exp.measurable)
      have hjac_m : Measurable (jacT T) := by
        unfold jacT; exact Real.continuous_exp.measurable.div (Real.continuous_sqrt.measurable.comp (measurable_const.sub (hx_m.pow_const 2)))
      have hbump_m : Measurable bump := by
        unfold bump; exact measurable_const.mul ((Real.continuous_sin.measurable.comp (measurable_const.mul (measurable_id.add measurable_const))).pow_const 4)
      have hu_m : Measurable (uParam N U) := by
        unfold uParam; exact (measurable_const.mul Real.continuous_exp.measurable).mul (Real.continuous_sqrt.measurable.comp (measurable_const.sub (hx_m.pow_const 2)))
      have hw_m : Measurable (fun t => wLine N (uParam N U t)) := by
        unfold wLine; exact measurable_const.sub ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hu_m)).mul measurable_const)
      have hZ_m : Measurable (fun t => ∑ ρ ∈ Zseq n, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ) := by
        refine Finset.measurable_sum (Zseq n) fun ρ _ => ?_
        unfold gammaKernel; exact measurable_const.mul (measurable_const.mul (hw_m.pow_const (-ρ)))
      have hL_m : Measurable (fun t => ∫ γ in useq n..vseq n, twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)) := by
        have hle : useq n ≤ vseq n := (hu_neg n).le.trans (hv_pos n).le
        simp_rw [intervalIntegral.integral_of_le hle]
        have hv_c : Continuous (fun γ : ℝ => vertical (1 / 4) γ) := by
          unfold vertical; exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        have hL_c : Continuous (fun γ : ℝ => χ.LFunction (vertical (1 / 4) γ)) := by
          rw [continuous_iff_continuousAt]; intro γ
          have hne1 : vertical (1 / 4) γ ≠ 1 := by intro h; have := congrArg Complex.re h; simp [vertical] at this
          exact ContinuousAt.comp (g := χ.LFunction) (f := vertical (1 / 4))
            (DirichletCharacter.differentiableAt_LFunction χ _ (Or.inl hne1)).continuousAt hv_c.continuousAt
        have hG_c : Continuous (fun γ : ℝ => Complex.Gamma (vertical (1 / 4) γ)) := by
          rw [continuous_iff_continuousAt]; intro γ
          have hne : ∀ m : ℕ, vertical (1 / 4) γ ≠ -(m : ℂ) := by
            intro m h; have := congrArg Complex.re h; simp [vertical] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
          exact ContinuousAt.comp (g := Complex.Gamma) (f := vertical (1 / 4))
            (Complex.differentiableAt_Gamma _ hne).continuousAt hv_c.continuousAt
        have hpair : Measurable (fun p : ℝ × ℝ =>
            twistIntegrand χ (wLine N (uParam N U p.1)) (vertical (1 / 4) p.2)) := by
          unfold twistIntegrand gammaKernel logDeriv
          exact (((((measurable_deriv χ.LFunction).comp hv_c.measurable).div hL_c.measurable).neg).comp measurable_snd).mul
            ((hG_c.measurable.comp measurable_snd).mul ((hw_m.comp measurable_fst).pow (hv_c.measurable.neg.comp measurable_snd)))
        exact hpair.stronglyMeasurable.integral_prod_right'.measurable
      have hGn_m : Measurable (G n) := (hZ_m.neg).add (measurable_const.mul hL_m)
      exact (ENNReal.measurable_ofReal.comp ((hbump_m.mul (measurable_const.mul hjac_m)).mul (hGn_m.norm.pow_const 2))).aemeasurable
    refine (MeasureTheory.lintegral_liminf_le' hG_aem).trans ?_
    exact Filter.liminf_le_of_frequently_le' (Filter.Eventually.of_forall hG_unif).frequently
  -- Convert back to real intervalIntegral and restrict from [-1/2, 3/2] to [0, 7/10] -> [U, 3/2 * U]!
  have hE_cont : Continuous (fun u : ℝ => ‖E u‖ ^ 2) := by
    have hw_c : Continuous (fun u : ℝ => wLine N u) := by
      unfold wLine; exact continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    have hw_ne : ∀ u : ℝ, wLine N u ≠ 0 := fun u h => by
      have := congrArg Complex.re h; rw [wLine_re, Complex.zero_re] at this; exact (inv_pos.mpr hN0).ne' this
    have hE_c : Continuous E := by
      dsimp only [E]
      refine (continuous_smoothedTwist_wLine χ hN1).sub ?_
      split_ifs
      · exact hw_c.inv₀ hw_ne
      · exact continuous_const
    exact hE_c.norm.pow 2
  have hu_cont : ContinuousOn (uParam N U) (Set.Icc (-1 / 2) (3 / 2)) :=
    fun t ht => (uParam_deriv hN0 hU0 hT ht.1 ht.2).continuousAt.continuousWithinAt
  have hfull_int : IntegrableOn (fun t => bump t * (U * jacT T t) * ‖E (uParam N U t)‖ ^ 2)
      (Set.Ioc (-1 / 2 : ℝ) (3 / 2 : ℝ)) volume := by
    have hcont : ContinuousOn (fun t => bump t * (U * jacT T t) * ‖E (uParam N U t)‖ ^ 2) (Set.Icc (-1 / 2) (3 / 2)) := by
      intro t ht
      have h1 : ContinuousAt bump t := (hasDerivAt_bump t).continuousAt
      have h2 : ContinuousAt (jacT T) t := (hasDerivAt_jacT hT ht.1 ht.2).continuousAt
      have h3 : ContinuousAt (fun s => ‖E (uParam N U s)‖ ^ 2) t :=
        hE_cont.continuousAt.comp (uParam_deriv hN0 hU0 hT ht.1 ht.2).continuousAt
      exact ((h1.mul (continuousAt_const.mul h2)).mul h3).continuousWithinAt
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hreal_bd : ∫ t in (-1 / 2 : ℝ)..(3 / 2 : ℝ), bump t * (U * jacT T t) * ‖E (uParam N U t)‖ ^ 2 ≤
      10 ^ 21 * (1 + leftGammaConst ^ 2) * T * (Real.log (3 * N)) ^ 2 := by
    have hnn : ∀ t ∈ Set.Ioc (-1 / 2 : ℝ) (3 / 2 : ℝ), 0 ≤ bump t * (U * jacT T t) * ‖E (uParam N U t)‖ ^ 2 := fun t ht => by
      unfold jacT; have := one_sub_xScale_sq_ge hT ht.1.le ht.2
      exact mul_nonneg (mul_nonneg (bump_nonneg t) (mul_nonneg hU0.le (by positivity))) (sq_nonneg _)
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 3 / 2)]
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 10 ^ 21 * (1 + leftGammaConst ^ 2) * T * (Real.log (3 * N)) ^ 2)]
    rw [ofReal_integral_eq_lintegral_ofReal hfull_int (ae_restrict_of_forall_mem measurableSet_Ioc hnn)]
    exact hfatou
  -- Restrict to [0, 7/10] where bump t ≥ 1, then change variables u = uParam N U t
  have hu0_le : uParam N U 0 ≤ U := by
    unfold uParam
    rw [Real.exp_zero, mul_one]
    have h1 : Real.sqrt (1 - (xScale T 0) ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith [sq_nonneg (xScale T 0)]
    exact mul_le_of_le_one_right hU0.le h1
  have hu7_ge : 3 / 2 * U ≤ uParam N U (7 / 10) := by
    unfold uParam
    have hexp : 17 / 10 ≤ Real.exp (7 / 10 : ℝ) := by linarith [Real.add_one_le_exp (7 / 10 : ℝ)]
    have hsq : 9 / 10 ≤ Real.sqrt (1 - (xScale T (7 / 10)) ^ 2) := by
      have := one_sub_xScale_sq_ge hT (by norm_num : (-1 / 2 : ℝ) ≤ 7 / 10) (by norm_num : (7 / 10 : ℝ) ≤ 3 / 2)
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hprod : 3 / 2 ≤ Real.exp (7 / 10 : ℝ) * Real.sqrt (1 - (xScale T (7 / 10)) ^ 2) := by
      have := mul_le_mul hexp hsq (by norm_num) (Real.exp_pos _).le
      linarith
    have := mul_le_mul_of_nonneg_left hprod hU0.le
    linarith
  have hcov : ∫ u in U..(3 / 2 * U), ‖E u‖ ^ 2 ≤ ∫ u in uParam N U 0..uParam N U (7 / 10), ‖E u‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set (hE_cont.integrableOn_Ioc)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun x hx => ⟨lt_of_le_of_lt hu0_le hx.1, hx.2.trans hu7_ge⟩)
  have hchg : ∫ u in uParam N U 0..uParam N U (7 / 10), ‖E u‖ ^ 2 =
      ∫ t in (0 : ℝ)..(7 / 10 : ℝ), (U * jacT T t) * ‖E (uParam N U t)‖ ^ 2 := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (7 / 10 : ℝ),
        HasDerivAt (uParam N U) (U * jacT T t) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 7 / 10)] at ht
      exact uParam_deriv hN0 hU0 hT (by linarith [ht.1]) (by linarith [ht.2])
    have hcont_d : ContinuousOn (fun t => U * jacT T t) (Set.uIcc (0 : ℝ) (7 / 10 : ℝ)) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 7 / 10)]
      intro t ht
      exact (continuousAt_const.mul (hasDerivAt_jacT hT (by linarith [ht.1]) (by linarith [ht.2])).continuousAt).continuousWithinAt
    have hres := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := 7 / 10)
      (f := uParam N U) (f' := fun t => U * jacT T t) (g := fun u => ‖E u‖ ^ 2)
      hderiv hcont_d hE_cont.continuousOn
    simpa only [Function.comp_def, mul_comm (‖E (uParam N U _)‖ ^ 2)] using hres.symm
  have hsub_int : ∫ t in (0 : ℝ)..(7 / 10 : ℝ), (U * jacT T t) * ‖E (uParam N U t)‖ ^ 2 ≤
      ∫ t in (-1 / 2 : ℝ)..(3 / 2 : ℝ), bump t * (U * jacT T t) * ‖E (uParam N U t)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 7 / 10),
      intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 3 / 2)]
    have hstep1 : ∫ t in Set.Ioc (0 : ℝ) (7 / 10 : ℝ), (U * jacT T t) * ‖E (uParam N U t)‖ ^ 2 ≤
        ∫ t in Set.Ioc (0 : ℝ) (7 / 10 : ℝ), bump t * (U * jacT T t) * ‖E (uParam N U t)‖ ^ 2 := by
      have hint0 : IntegrableOn (fun t => (U * jacT T t) * ‖E (uParam N U t)‖ ^ 2) (Set.Ioc (0 : ℝ) (7 / 10 : ℝ)) volume := by
        have hc : ContinuousOn (fun t => (U * jacT T t) * ‖E (uParam N U t)‖ ^ 2) (Set.Icc 0 (7 / 10)) := by
          intro t ht
          have h2 : ContinuousAt (jacT T) t := (hasDerivAt_jacT hT (by linarith [ht.1]) (by linarith [ht.2])).continuousAt
          have h3 : ContinuousAt (fun s => ‖E (uParam N U s)‖ ^ 2) t :=
            hE_cont.continuousAt.comp (uParam_deriv hN0 hU0 hT (by linarith [ht.1]) (by linarith [ht.2])).continuousAt
          exact ((continuousAt_const.mul h2).mul h3).continuousWithinAt
        exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      refine setIntegral_mono_on hint0 (hfull_int.mono_set (Set.Ioc_subset_Ioc (by norm_num) (by norm_num)))
        measurableSet_Ioc fun t ht => ?_
      have hjac_nn : 0 ≤ jacT T t := by unfold jacT; have := one_sub_xScale_sq_ge hT (show (-1 / 2 : ℝ) ≤ t by linarith [ht.1]) (show t ≤ 3 / 2 by linarith [ht.2]); positivity
      have hb1 : 1 ≤ bump t := bump_ge_one_on ht.1.le ht.2
      have hnn : 0 ≤ (U * jacT T t) * ‖E (uParam N U t)‖ ^ 2 := mul_nonneg (mul_nonneg hU0.le hjac_nn) (sq_nonneg _)
      have := mul_le_mul_of_nonneg_right hb1 hnn
      linarith
    have hstep2 : ∫ t in Set.Ioc (0 : ℝ) (7 / 10 : ℝ), bump t * (U * jacT T t) * ‖E (uParam N U t)‖ ^ 2 ≤
        ∫ t in Set.Ioc (-1 / 2 : ℝ) (3 / 2 : ℝ), bump t * (U * jacT T t) * ‖E (uParam N U t)‖ ^ 2 := by
      refine setIntegral_mono_set hfull_int ?_ (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc (by norm_num) (by norm_num)))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      unfold jacT; have := one_sub_xScale_sq_ge hT ht.1.le ht.2
      exact mul_nonneg (mul_nonneg (bump_nonneg t) (mul_nonneg hU0.le (by positivity))) (sq_nonneg _)
    exact hstep1.trans hstep2
  exact (hcov.trans (hchg.le.trans (hsub_int.trans hreal_bd)))

end

end KcDeviation
