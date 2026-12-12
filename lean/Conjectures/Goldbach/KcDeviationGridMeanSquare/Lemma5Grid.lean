import Mathlib
import Conjectures.Goldbach.KcDeviationGridMeanSquare.Lemma5

/-!
# Additive Grid L2 Bound (Lemma 5)

Extends `primitive_dyadic_l2_bound` to the full interval `[-ξ, ξ]` (`0 < ξ ≤ 2`) and all
residue classes `a mod q` via multiplicative and additive Parseval on `ZMod q`.
-/

namespace KcDeviation

open Complex Real MeasureTheory Filter Topology Finset ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle AddCircle

/-- The Ramanujan coefficient `c_q(a) / φ(q)` appearing at `a / q`. -/
noncomputable def ramanujanCoeff (q a : ℕ) [NeZero q] : ℂ :=
  charCoefficient (fun u : (ZMod q)ˣ => rationalAdditivePhase q a u) 1

lemma ramanujanCoeff_eq_moebius_div_totient (q a : ℕ) [NeZero q] (hcop : a.Coprime q) :
    ramanujanCoeff q a = ((moebius q : ℤ) : ℂ) / (q.totient : ℂ) :=
  rationalAdditive_principal q a hcop

private lemma wLine_neg (N u : ℝ) :
    wLine N (-u) = starRingEnd ℂ (wLine N u) := by
  unfold wLine
  simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

private lemma wLine_ne_zero {N : ℝ} (hN : 0 < N) (u : ℝ) : wLine N u ≠ 0 := by
  intro h
  have hre : (wLine N u).re = N⁻¹ := by
    unfold wLine
    simp [Complex.mul_re]
  rw [h, Complex.zero_re] at hre
  exact (inv_pos.mpr hN).ne' hre.symm

private lemma norm_wLine_sq (N u : ℝ) :
    ‖wLine N u‖ ^ 2 = (N⁻¹) ^ 2 + (2 * Real.pi * u) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold wLine
  simp [Complex.mul_re, Complex.mul_im]
  ring

private lemma wLine_re_eq (N u : ℝ) : (wLine N u).re = N⁻¹ := by
  unfold wLine
  simp [Complex.mul_re]

private lemma norm_wLine_ge_inv {N : ℝ} (hN : 0 < N) (u : ℝ) :
    N⁻¹ ≤ ‖wLine N u‖ := by
  have hre := wLine_re_eq N u
  calc N⁻¹ = |(wLine N u).re| := by rw [hre, abs_of_pos (inv_pos.mpr hN)]
    _ ≤ ‖wLine N u‖ := Complex.abs_re_le_norm _

private lemma norm_wLine_ge_two_pi_abs (N u : ℝ) :
    2 * Real.pi * |u| ≤ ‖wLine N u‖ := by
  have him : (wLine N u).im = -(2 * Real.pi * u) := by
    unfold wLine
    simp [Complex.mul_im]
  calc 2 * Real.pi * |u| = |(wLine N u).im| := by
        rw [him, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    _ ≤ ‖wLine N u‖ := Complex.abs_im_le_norm _

private lemma smoothedTwist_conj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {N : ℝ} (hN : 1 ≤ N) (u : ℝ) :
    smoothedTwist χ (wLine N (-u)) = starRingEnd ℂ (smoothedTwist χ⁻¹ (wLine N u)) := by
  unfold smoothedTwist
  rw [wLine_neg]
  have hsumm : Summable (fun n : ℕ =>
      χ⁻¹ (n : ZMod q) * (vonMangoldt n : ℂ) * Complex.exp (-(wLine N u * (n : ℂ)))) := by
    apply Summable.of_norm
    refine (mangoldtWeight_summable hN).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp, damped_norm]
    have hre : (-(wLine N u * (n : ℂ))).re = -(n : ℝ) / N := by
      have hN0 : 0 < N := by linarith
      simp [wLine, Complex.mul_re, div_eq_mul_inv]
      field_simp [hN0.ne']
    rw [hre, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
    have hχ : ‖χ⁻¹ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have h1 := mul_le_mul_of_nonneg_right hχ (vonMangoldt_nonneg (n := n))
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(n : ℝ) / N)).le
    linarith [one_mul (vonMangoldt n)]
  rw [Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  rw [map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, map_mul,
    Complex.conj_natCast]
  congr 2
  have hinv : starRingEnd ℂ (χ⁻¹ (n : ZMod q)) = χ (n : ZMod q) := by
    by_cases hu : IsUnit (n : ZMod q)
    · obtain ⟨u, hu_eq⟩ := hu
      rw [← hu_eq]
      have hmul : χ (u : ZMod q) * χ⁻¹ (u : ZMod q) = 1 := by
        rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (Units.isUnit u)]
      have hnorm : ‖χ (u : ZMod q)‖ = 1 := by
        have h1 : ‖χ (u : ZMod q)‖ ≤ 1 := χ.norm_le_one _
        have h2 : ‖χ⁻¹ (u : ZMod q)‖ ≤ 1 := χ⁻¹.norm_le_one _
        have h3 : ‖χ (u : ZMod q)‖ * ‖χ⁻¹ (u : ZMod q)‖ = 1 := by
          rw [← norm_mul, hmul, norm_one]
        nlinarith [norm_nonneg (χ (u : ZMod q)), norm_nonneg (χ⁻¹ (u : ZMod q))]
      have hconj : χ (u : ZMod q) * starRingEnd ℂ (χ (u : ZMod q)) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
      have heq : χ⁻¹ (u : ZMod q) = starRingEnd ℂ (χ (u : ZMod q)) :=
        mul_left_cancel₀ (by intro hz; rw [hz, zero_mul] at hmul; exact zero_ne_one hmul)
          (hmul.trans hconj.symm)
      rw [heq, Complex.conj_conj]
    · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu, RingHom.map_zero]
  exact hinv.symm

private lemma continuous_twist_diff_sq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {N : ℝ} (hN : 1 ≤ N) :
    Continuous (fun u : ℝ =>
      ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2) := by
  have hN0 : 0 < N := by linarith
  have h1 := continuous_smoothedTwist_wLine χ hN
  have h2 : Continuous (fun u : ℝ => if χ = 1 then (wLine N u)⁻¹ else (0 : ℂ)) := by
    by_cases hχ : χ = 1
    · simp only [hχ, ↓reduceIte]
      have hw : Continuous (fun u : ℝ => wLine N u) := by
        unfold wLine
        exact continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
      exact hw.inv₀ (fun u => wLine_ne_zero hN0 u)
    · simp only [hχ, ↓reduceIte]
      exact continuous_const
  exact ((h1.sub h2).norm).pow 2

private lemma log_three_N_ge_two {N : ℝ} (hN : 3 ≤ N) : 2 ≤ Real.log (3 * N) := by
  have h9 : (9 : ℝ) ≤ 3 * N := by linarith
  have he2 : Real.exp 2 ≤ 9 := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hle : Real.exp 2 ≤ 3 * N := le_trans he2 h9
  have := Real.log_le_log (Real.exp_pos 2) hle
  rwa [Real.log_exp] at this

private lemma log_sq_le_twelve_mul {N : ℝ} (hN : 3 ≤ N) :
    (Real.log (3 * N)) ^ 2 ≤ 12 * N := by
  have hsqrt : 0 < Real.sqrt (3 * N) := Real.sqrt_pos.mpr (by linarith)
  have hlog_le : Real.log (Real.sqrt (3 * N)) ≤ Real.sqrt (3 * N) :=
    le_trans (Real.log_le_sub_one_of_pos hsqrt) (by linarith)
  have hlog : Real.log (3 * N) = 2 * Real.log (Real.sqrt (3 * N)) := by
    rw [Real.log_sqrt (by linarith : (0 : ℝ) ≤ 3 * N)]; ring
  have hnonneg : 0 ≤ Real.log (3 * N) := Real.log_nonneg (by linarith)
  have hle : Real.log (3 * N) ≤ 2 * Real.sqrt (3 * N) := by linarith
  calc (Real.log (3 * N)) ^ 2 ≤ (2 * Real.sqrt (3 * N)) ^ 2 := by nlinarith
    _ = 4 * (3 * N) := by rw [mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 3 * N)]; norm_num
    _ = 12 * N := by ring

private lemma primitive_pos_tail_l2 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive)
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2)
    {N ξ : ℝ} (hN : 3 ≤ N) (hξ1 : 1 / N < ξ) (hξ2 : ξ ≤ 1 / 2) (hqN : (q : ℝ) ≤ N) :
    ∫ u in (1 / N)..ξ,
      ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2 ≤
      3 * 10 ^ 21 * (1 + leftGammaConst ^ 2) * (N * ξ) * (Real.log (3 * N)) ^ 2 := by
  classical
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hf_cont := continuous_twist_diff_sq χ hN1
  have hbase : (1 : ℝ) < 3 / 2 := by norm_num
  have hex : ∃ K : ℕ, ξ ≤ (3 / 2 : ℝ) ^ K / N := by
    have ht := tendsto_pow_atTop_atTop_of_one_lt hbase
    rw [Filter.tendsto_atTop] at ht
    obtain ⟨K, hK⟩ := (ht (N * ξ)).exists
    refine ⟨K, ?_⟩
    rw [le_div_iff₀ hN0]
    linarith
  let K := Nat.find hex
  have hK_ge : ξ ≤ (3 / 2 : ℝ) ^ K / N := Nat.find_spec hex
  have hK_pos : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := Nat.eq_zero_of_not_pos h0
    rw [hK0, pow_zero] at hK_ge
    linarith
  have hKm1 : (3 / 2 : ℝ) ^ (K - 1) / N < ξ := by
    have hlt : K - 1 < K := Nat.sub_lt hK_pos zero_lt_one
    exact lt_of_not_ge (Nat.find_min hex hlt)
  let U : ℕ → ℝ := fun k => (3 / 2 : ℝ) ^ k / N
  have hU_step (k : ℕ) : U (k + 1) = 3 / 2 * U k := by
    dsimp only [U]
    rw [pow_succ']
    ring
  have hsplit : ∫ u in U 0..U K,
      ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2 =
      ∑ k ∈ Finset.range K, ∫ u in U k..U (k + 1),
        ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2 := by
    symm
    exact intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ => hf_cont.intervalIntegrable (μ := volume) _ _)
  have hle_ext : ∫ u in (1 / N)..ξ,
      ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2 ≤
      ∫ u in U 0..U K,
        ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2 := by
    have hU0 : U 0 = 1 / N := by simp [U]
    rw [hU0]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (1 / N) ξ) (hf_cont.intervalIntegrable (μ := volume) ξ (U K))]
    have htail : 0 ≤ ∫ u in ξ..U K,
        ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2 :=
      intervalIntegral.integral_nonneg hK_ge (fun _ _ => sq_nonneg _)
    linarith
  have hterm : ∀ k ∈ Finset.range K,
      ∫ u in U k..U (k + 1),
        ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2 ≤
      10 ^ 21 * (1 + leftGammaConst ^ 2) * (N * U k) * (Real.log (3 * N)) ^ 2 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [hU_step k]
    have hUk1 : 1 / N ≤ U k := by
      dsimp only [U]
      apply div_le_div_of_nonneg_right _ hN0.le
      exact one_le_pow₀ (by norm_num)
    have hUk2 : U k ≤ 1 / 2 := by
      have hk_le : k ≤ K - 1 := Nat.le_sub_one_of_lt hk
      have hpow : (3 / 2 : ℝ) ^ k ≤ (3 / 2 : ℝ) ^ (K - 1) :=
        pow_le_pow_right₀ (by norm_num) hk_le
      have hle1 : U k ≤ U (K - 1) := div_le_div_of_nonneg_right hpow hN0.le
      exact le_trans hle1 (le_trans hKm1.le hξ2)
    exact primitive_dyadic_l2_bound χ hprim hGRH hN hUk1 hUk2 hqN
  have hsum_U : ∑ k ∈ Finset.range K, U k ≤ 3 * ξ := by
    have hsum_geom : ∑ k ∈ Finset.range K, (3 / 2 : ℝ) ^ k = 2 * ((3 / 2 : ℝ) ^ K - 1) := by
      rw [geom_sum_eq (by norm_num : (3 / 2 : ℝ) ≠ 1)]
      ring
    have h1 : ∑ k ∈ Finset.range K, U k = (∑ k ∈ Finset.range K, (3 / 2 : ℝ) ^ k) / N := by
      simp only [U, Finset.sum_div]
    rw [h1, hsum_geom]
    have hK_eq : (3 / 2 : ℝ) ^ K = 3 / 2 * (3 / 2 : ℝ) ^ (K - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hK_pos, pow_succ']
    calc 2 * ((3 / 2 : ℝ) ^ K - 1) / N ≤ 2 * (3 / 2 : ℝ) ^ K / N := by
          apply div_le_div_of_nonneg_right _ hN0.le
          linarith
      _ = 3 * ((3 / 2 : ℝ) ^ (K - 1) / N) := by rw [hK_eq]; ring
      _ ≤ 3 * ξ := by linarith
  calc ∫ u in (1 / N)..ξ,
        ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2
      ≤ ∑ k ∈ Finset.range K, ∫ u in U k..U (k + 1),
          ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2 := by
        linarith [hle_ext, hsplit]
    _ ≤ ∑ k ∈ Finset.range K,
          10 ^ 21 * (1 + leftGammaConst ^ 2) * (N * U k) * (Real.log (3 * N)) ^ 2 :=
        Finset.sum_le_sum hterm
    _ = 10 ^ 21 * (1 + leftGammaConst ^ 2) * N * (Real.log (3 * N)) ^ 2 *
          (∑ k ∈ Finset.range K, U k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ ≤ 10 ^ 21 * (1 + leftGammaConst ^ 2) * N * (Real.log (3 * N)) ^ 2 * (3 * ξ) := by
        apply mul_le_mul_of_nonneg_left hsum_U
        positivity
    _ = 3 * 10 ^ 21 * (1 + leftGammaConst ^ 2) * (N * ξ) * (Real.log (3 * N)) ^ 2 := by ring

private lemma primitive_center_l2
    (hGRH : ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → ψ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (N δ : ℝ), 3 ≤ N → (q : ℝ) ≤ N → 0 < δ → δ ≤ 1 / N →
      ∫ u in -δ..δ,
        ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2 ≤
        C * (N * δ) * (Real.log (3 * N)) ^ 2 := by
  obtain ⟨C0, hC0, hpt⟩ := primitive_smoothedTwist_bound
  -- Also handle 3 ≤ N < 8 directly via trivial bound
  let Bsmall : ℝ := (∑' n : ℕ, ‖mangoldtWeight 8 n‖) + 8
  have hBsmall_pos : 0 < Bsmall := by
    have hnonneg : 0 ≤ ∑' n : ℕ, ‖mangoldtWeight 8 n‖ := tsum_nonneg (fun _ => norm_nonneg _)
    linarith
  let C : ℝ := max (2 * (C0 * 7 * 4) ^ 2) (2 * Bsmall ^ 2)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro q _ χ hprim N δ hN hqN hδ0 hδ1
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hlog2 : 2 ≤ Real.log (3 * N) := log_three_N_ge_two hN
  have hf_cont := continuous_twist_diff_sq χ hN1
  have hpointwise : ∀ u ∈ Set.Icc (-δ) δ,
      ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2 ≤
      (C / 2) * N * (Real.log (3 * N)) ^ 2 := by
    intro u hu
    have habs : |u| ≤ 1 / N := le_trans (abs_le.mpr hu) hδ1
    by_cases hN8 : 8 ≤ N
    · -- Use primitive_smoothedTwist_bound
      have hw_re : 0 < (wLine N u).re := by rw [wLine_re_eq]; positivity
      have hw_sq : ‖wLine N u‖ ^ 2 ≤ 49 / N ^ 2 := by
        rw [norm_wLine_sq]
        have hu2 : u ^ 2 ≤ (1 / N) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        have hpi : Real.pi < 3.2 := Real.pi_lt_d2.trans (by norm_num)
        have h4pi2 : (2 * Real.pi) ^ 2 ≤ 48 := by nlinarith [Real.pi_pos]
        calc (N⁻¹) ^ 2 + (2 * Real.pi * u) ^ 2
            = (N⁻¹) ^ 2 + (2 * Real.pi) ^ 2 * u ^ 2 := by ring
          _ ≤ (N⁻¹) ^ 2 + 48 * (1 / N) ^ 2 := by nlinarith
          _ = 49 / N ^ 2 := by field_simp [hN0.ne']; ring
      have hw_norm_le : ‖wLine N u‖ ≤ 7 / N := by
        have hsq : ‖wLine N u‖ ^ 2 ≤ (7 / N) ^ 2 := by
          calc ‖wLine N u‖ ^ 2 ≤ 49 / N ^ 2 := hw_sq
            _ = (7 / N) ^ 2 := by ring
        nlinarith [norm_nonneg (wLine N u), show (0 : ℝ) ≤ 7 / N by positivity]
      have hw_le1 : ‖wLine N u‖ ≤ 1 := by
        calc ‖wLine N u‖ ≤ 7 / N := hw_norm_le
          _ ≤ 7 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN8
          _ ≤ 1 := by norm_num
      have hT_le : ‖wLine N u‖ / (wLine N u).re ≤ 7 := by
        rw [wLine_re_eq, div_inv_eq_mul]
        calc ‖wLine N u‖ * N ≤ (7 / N) * N := mul_le_mul_of_nonneg_right hw_norm_le hN0.le
          _ = 7 := by field_simp [hN0.ne']
      have hw_ge : N⁻¹ ≤ ‖wLine N u‖ := norm_wLine_ge_inv hN0 u
      have hrpow : ‖wLine N u‖ ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt N := by
        have h1 : ‖wLine N u‖ ^ (-(1 / 2 : ℝ)) ≤ (N⁻¹) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hw_ge (by norm_num)
        have h2 : (N⁻¹) ^ (-(1 / 2 : ℝ)) = Real.sqrt N := by
          rw [Real.inv_rpow hN0.le, Real.rpow_neg hN0.le, inv_inv, Real.sqrt_eq_rpow]
        linarith
      have hlog_bd : Real.log ((q : ℝ) * (2 + ‖wLine N u‖ / (wLine N u).re)) + 2 ≤
          4 * Real.log (3 * N) := by
        have hqpos : (0 : ℝ) < q := by exact_mod_cast q.pos_of_neZero
        have harg : (q : ℝ) * (2 + ‖wLine N u‖ / (wLine N u).re) ≤ (3 * N) ^ 2 := by
          have h1 : (q : ℝ) * (2 + ‖wLine N u‖ / (wLine N u).re) ≤ N * 9 := by
            have hT0 : 0 ≤ ‖wLine N u‖ / (wLine N u).re := by positivity
            nlinarith
          nlinarith
        have hlog1 : Real.log ((q : ℝ) * (2 + ‖wLine N u‖ / (wLine N u).re)) ≤
            Real.log ((3 * N) ^ 2) :=
          Real.log_le_log (by positivity) harg
        rw [Real.log_pow] at hlog1
        push_cast at hlog1
        linarith
      have hbd := hpt q χ hprim (hGRH q χ hprim) (wLine N u) hw_re hw_le1
      dsimp only at hbd
      have hnorm : ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ≤
          (C0 * 7 * 4) * Real.sqrt N * Real.log (3 * N) := by
        have h1 : ‖wLine N u‖ ^ (-(1 / 2 : ℝ)) * (‖wLine N u‖ / (wLine N u).re) ≤
            Real.sqrt N * 7 := by
          apply mul_le_mul hrpow hT_le (by positivity) (Real.sqrt_nonneg _)
        have h2 : 0 ≤ Real.log ((q : ℝ) * (2 + ‖wLine N u‖ / (wLine N u).re)) + 2 := by
          have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast q.pos_of_neZero
          have hT0 : 0 ≤ ‖wLine N u‖ / (wLine N u).re := by positivity
          have : (1 : ℝ) ≤ (q : ℝ) * (2 + ‖wLine N u‖ / (wLine N u).re) := by nlinarith
          linarith [Real.log_nonneg this]
        have h3 := mul_le_mul h1 hlog_bd h2 (by positivity)
        have h4 := mul_le_mul_of_nonneg_left h3 hC0.le
        linarith
      calc ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2
          ≤ ((C0 * 7 * 4) * Real.sqrt N * Real.log (3 * N)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = (C0 * 7 * 4) ^ 2 * N * (Real.log (3 * N)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hN0.le]
        _ ≤ (C / 2) * N * (Real.log (3 * N)) ^ 2 := by
            have hC1 : (C0 * 7 * 4) ^ 2 ≤ C / 2 := by
              have : 2 * (C0 * 7 * 4) ^ 2 ≤ C := le_max_left _ _
              linarith
            have hNN : 0 ≤ N * (Real.log (3 * N)) ^ 2 := by positivity
            nlinarith
    · -- Trivial bound for 3 ≤ N < 8
      push_neg at hN8
      have hst : ‖smoothedTwist χ (wLine N u)‖ ≤ ∑' n : ℕ, ‖mangoldtWeight 8 n‖ := by
        unfold smoothedTwist
        have hle_term : ∀ n : ℕ,
            ‖χ (n : ZMod q) * (vonMangoldt n : ℂ) * Complex.exp (-(wLine N u * (n : ℂ)))‖ ≤
            ‖mangoldtWeight 8 n‖ := by
          intro n
          rw [norm_mul, norm_mul, Complex.norm_exp, damped_norm]
          have hre : (-(wLine N u * (n : ℂ))).re = -(n : ℝ) / N := by
            simp [wLine, Complex.mul_re, div_eq_mul_inv]
            field_simp [hN0.ne']
          rw [hre, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
          have hχ : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _
          have hexp : Real.exp (-(n : ℝ) / N) ≤ Real.exp (-(n : ℝ) / 8) := by
            apply Real.exp_le_exp.mpr
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) hN0 hN8.le
          have h1 : ‖χ (n : ZMod q)‖ * vonMangoldt n ≤ vonMangoldt n :=
            mul_le_of_le_one_left vonMangoldt_nonneg hχ
          exact mul_le_mul h1 hexp (Real.exp_pos _).le vonMangoldt_nonneg
        have hsumm1 : Summable (fun n : ℕ =>
            ‖χ (n : ZMod q) * (vonMangoldt n : ℂ) * Complex.exp (-(wLine N u * (n : ℂ)))‖) :=
          (mangoldtWeight_summable (by norm_num : (1 : ℝ) ≤ 8)).of_nonneg_of_le
            (fun _ => norm_nonneg _) hle_term
        exact (norm_tsum_le_tsum_norm hsumm1).trans
          (hsumm1.tsum_le_tsum hle_term (mangoldtWeight_summable (by norm_num : (1 : ℝ) ≤ 8)))
      have hpole : ‖if χ = 1 then (wLine N u)⁻¹ else (0 : ℂ)‖ ≤ 8 := by
        split_ifs
        · rw [norm_inv]
          have hge := norm_wLine_ge_inv hN0 u
          have h1 : ‖wLine N u‖⁻¹ ≤ N := by
            rw [inv_le_comm₀ (lt_of_lt_of_le (inv_pos.mpr hN0) hge) hN0]
            exact hge
          linarith
        · simp
      have hdiff : ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ≤ Bsmall :=
        (norm_sub_le _ _).trans (by linarith)
      calc ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2
          ≤ Bsmall ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
        _ ≤ Bsmall ^ 2 * (N * (Real.log (3 * N)) ^ 2) := by
            have h1 : 1 ≤ N * (Real.log (3 * N)) ^ 2 := by nlinarith
            nlinarith [sq_nonneg Bsmall]
        _ ≤ (C / 2) * N * (Real.log (3 * N)) ^ 2 := by
            have hC2 : Bsmall ^ 2 ≤ C / 2 := by
              have : 2 * Bsmall ^ 2 ≤ C := le_max_right _ _
              linarith
            have hNN : 0 ≤ N * (Real.log (3 * N)) ^ 2 := by positivity
            nlinarith
  have hle_int : ∫ u in -δ..δ,
      ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2 ≤
      ∫ _u in -δ..δ, ((C / 2) * N * (Real.log (3 * N)) ^ 2) := by
    refine intervalIntegral.integral_mono_on (by linarith) (hf_cont.intervalIntegrable (μ := volume) _ _)
      (intervalIntegrable_const (μ := volume)) hpointwise
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle_int
  linarith

private lemma primitive_full_l2
    (hGRH : ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → ψ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (N ξ : ℝ), 3 ≤ N → (q : ℝ) ≤ N → 0 < ξ → ξ ≤ 1 / 2 →
      ∫ u in -ξ..ξ,
        ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2 ≤
        C * (N * ξ) * (Real.log (3 * N)) ^ 2 := by
  obtain ⟨Cc, hCc, hcenter⟩ := primitive_center_l2 hGRH
  let Ct : ℝ := 3 * 10 ^ 21 * (1 + leftGammaConst ^ 2)
  refine ⟨Cc + 2 * Ct, by positivity, ?_⟩
  intro q _ χ hprim N ξ hN hqN hξ0 hξ2
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  by_cases hsmall : ξ ≤ 1 / N
  · have h1 := hcenter q χ hprim N ξ hN hqN hξ0 hsmall
    have hNN : 0 ≤ (N * ξ) * (Real.log (3 * N)) ^ 2 := by positivity
    nlinarith [show (0 : ℝ) ≤ Ct by positivity]
  · push_neg at hsmall
    have hf_cont := continuous_twist_diff_sq χ hN1
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-ξ) (-(1 / N)))
      (hf_cont.intervalIntegrable (μ := volume) (-(1 / N)) (1 / N))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-ξ) (1 / N))
      (hf_cont.intervalIntegrable (μ := volume) (1 / N) ξ)
    -- Center piece
    have hmid : ∫ u in -(1 / N)..(1 / N),
        ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2 ≤
        Cc * (N * ξ) * (Real.log (3 * N)) ^ 2 := by
      have h1 := hcenter q χ hprim N (1 / N) hN hqN (by positivity) le_rfl
      have hle : N * (1 / N) ≤ N * ξ := mul_le_mul_of_nonneg_left hsmall.le hN0.le
      have hfac : 0 ≤ Cc * (Real.log (3 * N)) ^ 2 := by positivity
      nlinarith
    -- Positive tail
    have hpos := primitive_pos_tail_l2 χ hprim (hGRH q χ hprim) hN hsmall hξ2 hqN
    -- Negative tail via u ↦ -u and χ⁻¹
    have hprim_inv : χ⁻¹.IsPrimitive := by
      rw [DirichletCharacter.isPrimitive_def] at hprim ⊢
      rwa [DirichletCharacter.conductor_inv]
    have hneg_eq : ∫ u in -ξ..-(1 / N),
        ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2 =
        ∫ u in (1 / N)..ξ,
        ‖smoothedTwist χ⁻¹ (wLine N u) - (if χ⁻¹ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2 := by
      rw [← intervalIntegral.integral_comp_neg (a := 1 / N) (b := ξ)]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [smoothedTwist_conj χ hN1 u, wLine_neg]
      have hif : (if χ = 1 then (starRingEnd ℂ (wLine N u))⁻¹ else (0 : ℂ)) =
          starRingEnd ℂ (if χ⁻¹ = 1 then (wLine N u)⁻¹ else 0) := by
        by_cases hχ : χ = 1
        · have hχ' : χ⁻¹ = 1 := by rw [hχ, inv_one]
          simp [hχ, hχ']
        · have hχ' : χ⁻¹ ≠ 1 := fun h => hχ (inv_eq_one.mp h)
          simp [hχ, hχ']
      rw [hif, ← map_sub, RCLike.norm_conj]
    have hneg : ∫ u in -ξ..-(1 / N),
        ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2 ≤
        Ct * (N * ξ) * (Real.log (3 * N)) ^ 2 := by
      rw [hneg_eq]
      exact primitive_pos_tail_l2 χ⁻¹ hprim_inv (hGRH q χ⁻¹ hprim_inv) hN hsmall hξ2 hqN
    linarith

private lemma smoothedTwist_eq_sequenceTwist {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N u : ℝ) :
    smoothedTwist χ (wLine N u) = sequenceTwist χ (arcDampedWeight (wLine N u)) := by
  unfold smoothedTwist sequenceTwist arcDampedWeight
  refine tsum_congr fun n => ?_
  ring

private lemma any_char_l2
    (hGRH : ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → ψ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (N ξ : ℝ), 3 ≤ N → (q : ℝ) ≤ N → 0 < ξ → ξ ≤ 1 / 2 →
      ∫ u in -ξ..ξ,
        ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2 ≤
        C * (N * ξ) * (Real.log (3 * N)) ^ 2 := by
  obtain ⟨Cp, hCp, hprim_bd⟩ := primitive_full_l2 hGRH
  refine ⟨2 * Cp + 1000, by positivity, ?_⟩
  intro q _ χ N ξ hN hqN hξ0 hξ2
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  let d := χ.conductor
  have hd_dvd : d ∣ q := χ.conductor_dvd_level
  haveI : NeZero d := ⟨ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd (NeZero.pos q))⟩
  let χ₀ : DirichletCharacter ℂ d := χ.primitiveCharacter
  have hprim : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hchange : χ₀.changeLevel hd_dvd = χ := χ.changeLevel_primitiveCharacter
  have hdN : (d : ℝ) ≤ N :=
    le_trans (by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) hd_dvd) hqN
  have h1_iff : χ = 1 ↔ χ₀ = 1 := by
    constructor
    · intro h
      have : χ₀.changeLevel hd_dvd = (1 : DirichletCharacter ℂ d).changeLevel hd_dvd := by
        rw [hchange, h, DirichletCharacter.changeLevel_one]
      exact DirichletCharacter.changeLevel_injective hd_dvd this
    · intro h
      rw [← hchange, h, DirichletCharacter.changeLevel_one]
  have hbad : badMass q N ≤ 3 * (Real.log (3 * N)) ^ 2 := by
    have hb := badMass_bound q hN1
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hlogq : Real.log (q : ℝ) ≤ Real.log (3 * N) :=
      Real.log_le_log (by exact_mod_cast q.pos_of_neZero) (by linarith)
    have hlogN1 : Real.log N + 1 ≤ 3 / 2 * Real.log (3 * N) := by
      have h1 : Real.log N ≤ Real.log (3 * N) := Real.log_le_log hN0 (by linarith)
      have h2 := log_three_N_ge_two hN
      linarith
    have hdiv : Real.log (q : ℝ) / Real.log 2 ≤ 2 * Real.log (3 * N) := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast q.pos_of_neZero)]
    have hnonneg : 0 ≤ Real.log N + 1 := by linarith [Real.log_nonneg hN1]
    have hmul := mul_le_mul hdiv hlogN1 hnonneg (by linarith [log_three_N_ge_two hN])
    linarith
  have hpt_le : ∀ u : ℝ,
      ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2 ≤
      2 * ‖smoothedTwist χ₀ (wLine N u) - (if χ₀ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2 +
      2 * (badMass q N) ^ 2 := by
    intro u
    have hdiff : ‖smoothedTwist χ (wLine N u) - smoothedTwist χ₀ (wLine N u)‖ ≤ badMass q N := by
      rw [smoothedTwist_eq_sequenceTwist, smoothedTwist_eq_sequenceTwist, ← hchange]
      exact sequenceTwist_changeLevel hd_dvd χ₀ hN1 (arcDampedWeight (wLine N u))
        (norm_arcDampedWeight N u)
    have hif_eq : (if χ = 1 then (wLine N u)⁻¹ else (0 : ℂ)) =
        (if χ₀ = 1 then (wLine N u)⁻¹ else 0) := by
      by_cases h : χ = 1
      · simp [h, h1_iff.mp h]
      · simp [h, mt h1_iff.mpr h]
    rw [hif_eq]
    set a := smoothedTwist χ (wLine N u) - smoothedTwist χ₀ (wLine N u)
    set b := smoothedTwist χ₀ (wLine N u) - (if χ₀ = 1 then (wLine N u)⁻¹ else 0)
    have hsplit : smoothedTwist χ (wLine N u) - (if χ₀ = 1 then (wLine N u)⁻¹ else 0) = a + b := by
      dsimp only [a, b]; ring
    rw [hsplit]
    have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    have hsq : ‖a + b‖ ^ 2 ≤ 2 * ‖b‖ ^ 2 + 2 * ‖a‖ ^ 2 := by
      have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have ha2 : ‖a‖ ^ 2 ≤ (badMass q N) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    linarith
  have hint_le : ∫ u in -ξ..ξ,
      ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2 ≤
      2 * (∫ u in -ξ..ξ,
        ‖smoothedTwist χ₀ (wLine N u) - (if χ₀ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2) +
      4 * ξ * (badMass q N) ^ 2 := by
    have h1 := (continuous_twist_diff_sq χ hN1).intervalIntegrable (μ := volume) (-ξ) ξ
    have h2 := ((continuous_twist_diff_sq χ₀ hN1).const_mul 2).intervalIntegrable (μ := volume) (-ξ) ξ
    have h3 : IntervalIntegrable (fun _ : ℝ => 2 * (badMass q N) ^ 2) volume (-ξ) ξ :=
      (intervalIntegrable_const (μ := volume))
    have hmono := intervalIntegral.integral_mono_on (by linarith : -ξ ≤ ξ) h1 (h2.add h3)
      (fun u _ => hpt_le u)
    rw [intervalIntegral.integral_add h2 h3, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hprim_i := hprim_bd d χ₀ hprim N ξ hN hdN hξ0 hξ2
  have hbad_sq : 4 * ξ * (badMass q N) ^ 2 ≤ 1000 * (N * ξ) * (Real.log (3 * N)) ^ 2 := by
    have hbad_nonneg : 0 ≤ badMass q N := by
      unfold badMass
      exact tsum_nonneg fun n => by split_ifs <;> positivity [vonMangoldt_nonneg (n := n)]
    have hb2 : (badMass q N) ^ 2 ≤ 9 * (Real.log (3 * N)) ^ 4 := by
      calc (badMass q N) ^ 2 ≤ (3 * (Real.log (3 * N)) ^ 2) ^ 2 :=
            pow_le_pow_left₀ hbad_nonneg hbad 2
        _ = 9 * (Real.log (3 * N)) ^ 4 := by ring
    have hl2 : (Real.log (3 * N)) ^ 2 ≤ 12 * N := log_sq_le_twelve_mul hN
    have hl4 : (Real.log (3 * N)) ^ 4 ≤ 12 * N * (Real.log (3 * N)) ^ 2 := by
      calc (Real.log (3 * N)) ^ 4 = (Real.log (3 * N)) ^ 2 * (Real.log (3 * N)) ^ 2 := by ring
        _ ≤ (12 * N) * (Real.log (3 * N)) ^ 2 :=
            mul_le_mul_of_nonneg_right hl2 (sq_nonneg _)
    have h4 : 4 * ξ * (badMass q N) ^ 2 ≤ 432 * (N * ξ) * (Real.log (3 * N)) ^ 2 := by
      nlinarith
    have hNN : 0 ≤ (N * ξ) * (Real.log (3 * N)) ^ 2 := by positivity
    nlinarith
  linarith

/-- Exact additive + multiplicative Parseval identity on `ZMod q`. -/
private lemma additive_multiplicative_parseval (q : ℕ) [NeZero q]
    (c : DirichletCharacter ℂ q → ℂ) :
    ∑ a ∈ Finset.range q,
      ‖∑ χ : DirichletCharacter ℂ q,
        charCoefficient (fun u : (ZMod q)ˣ => rationalAdditivePhase q a u) χ * c χ‖ ^ 2 =
      ((q : ℝ) / (q.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ q, ‖c χ‖ ^ 2 := by
  classical
  have hφ_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hφ_ne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hφ_pos.ne'
  -- Step 1: rewrite inner sum over χ as ∑ u : (ZMod q)ˣ, stdAddChar (a * u) * H u
  let H : (ZMod q)ˣ → ℂ := fun u =>
    (∑ χ : DirichletCharacter ℂ q, starRingEnd ℂ (χ (u : ZMod q)) * c χ) / (q.totient : ℂ)
  have hinner (a : ℕ) :
      (∑ χ : DirichletCharacter ℂ q,
        charCoefficient (fun u : (ZMod q)ˣ => rationalAdditivePhase q a u) χ * c χ) =
      ∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((a : ZMod q) * (u : ZMod q)) * H u := by
    simp only [charCoefficient, rationalAdditivePhase, div_mul_eq_mul_div₀, ← Finset.sum_div,
      Finset.sum_mul, H, mul_div_assoc', ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    ring
  simp_rw [hinner]
  -- Step 2: reindex ∑ a ∈ range q to ∑ a : ZMod q
  have hsum_zmod :
      (∑ a ∈ Finset.range q,
        ‖∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((a : ZMod q) * (u : ZMod q)) * H u‖ ^ 2) =
      ∑ a : ZMod q,
        ‖∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q)) * H u‖ ^ 2 := by
    refine Finset.sum_bij (fun a _ => (a : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb hab
      rw [Finset.mem_range] at ha hb
      have := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
    · intro a _
      exact ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
  rw [hsum_zmod]
  -- Step 3: prove complex identity and take real part
  have hC1 :
      (∑ a : ZMod q,
        ((‖∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q)) * H u‖ ^ 2 : ℝ) : ℂ)) =
      (q : ℂ) * ∑ u : (ZMod q)ˣ, ((‖H u‖ ^ 2 : ℝ) : ℂ) := by
    have hnormSq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnormSq, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    trans ∑ u : (ZMod q)ˣ, ∑ v : (ZMod q)ˣ,
        (H u * starRingEnd ℂ (H v)) *
          ∑ a : ZMod q, ZMod.stdAddChar (a * (u : ZMod q)) *
            starRingEnd ℂ (ZMod.stdAddChar (a * (v : ZMod q)))
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    · have horth (u v : (ZMod q)ˣ) :
          (∑ a : ZMod q, ZMod.stdAddChar (a * (u : ZMod q)) *
            starRingEnd ℂ (ZMod.stdAddChar (a * (v : ZMod q)))) =
          if u = v then (q : ℂ) else 0 := by
        have hterm (a : ZMod q) :
            ZMod.stdAddChar (a * (u : ZMod q)) *
              starRingEnd ℂ (ZMod.stdAddChar (a * (v : ZMod q))) =
            ZMod.stdAddChar (a * ((u : ZMod q) - (v : ZMod q))) := by
          rw [mul_sub, AddChar.map_sub_eq_div, div_eq_mul_inv]
          congr 1
          have hnorm1 : ‖ZMod.stdAddChar (a * (v : ZMod q))‖ = 1 := by
            simp [ZMod.stdAddChar_apply]
          have hmc : ZMod.stdAddChar (a * (v : ZMod q)) *
              starRingEnd ℂ (ZMod.stdAddChar (a * (v : ZMod q))) = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]; norm_num
          exact eq_inv_of_mul_eq_one_right hmc
        simp_rw [hterm]
        by_cases huv : u = v
        · subst huv
          simp [ZMod.card]
        · rw [ite_eq_right huv]
          have hne : (u : ZMod q) - (v : ZMod q) ≠ 0 :=
            sub_ne_zero.mpr (fun h => huv (Units.ext h))
          -- Shift by any c with stdAddChar (c * (u - v)) ≠ 1: take c = 1!
          have hchar_ne : ZMod.stdAddChar ((u : ZMod q) - (v : ZMod q)) ≠ 1 := by
            intro h1
            have hval : ((u : ZMod q) - (v : ZMod q)).val < q := ZMod.val_lt _
            have hval_pos : 0 < ((u : ZMod q) - (v : ZMod q)).val := by
              by_contra h0
              have hz : ((u : ZMod q) - (v : ZMod q)).val = 0 := Nat.eq_zero_of_not_pos h0
              exact hne ((ZMod.val_eq_zero _).mp hz)
            have hstd : ZMod.stdAddChar ((u : ZMod q) - (v : ZMod q)) =
                Complex.exp (2 * Real.pi * Complex.I * (((u : ZMod q) - (v : ZMod q)).val : ℂ) / (q : ℂ)) := by
              have hcoe : ((u : ZMod q) - (v : ZMod q)) = ((((u : ZMod q) - (v : ZMod q)).val : ℤ) : ZMod q) := by
                simp
              conv_lhs => rw [hcoe]
              rw [ZMod.stdAddChar_coe]
              push_cast; rfl
            rw [hstd] at h1
            rw [Complex.exp_eq_one_iff] at h1
            obtain ⟨k, hk⟩ := h1
            have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
            have hk_eq : (((u : ZMod q) - (v : ZMod q)).val : ℝ) / (q : ℝ) = (k : ℝ) := by
              have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
                simp [Real.pi_ne_zero, Complex.I_ne_zero]
              have hc : ((((u : ZMod q) - (v : ZMod q)).val : ℂ) / (q : ℂ)) = (k : ℂ) := by
                apply mul_right_cancel₀ hpi
                calc ((((u : ZMod q) - (v : ZMod q)).val : ℂ) / (q : ℂ)) * (2 * Real.pi * Complex.I)
                    = 2 * Real.pi * Complex.I * (((u : ZMod q) - (v : ZMod q)).val : ℂ) / (q : ℂ) := by ring
                  _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
              have hc' : (((((u : ZMod q) - (v : ZMod q)).val : ℝ) / (q : ℝ) : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
                push_cast; exact hc
              exact Complex.ofReal_injective hc' 
            have hlt1 : (((u : ZMod q) - (v : ZMod q)).val : ℝ) / (q : ℝ) < 1 :=
              (div_lt_one hqpos).mpr (by exact_mod_cast hval)
            have hgt0 : 0 < (((u : ZMod q) - (v : ZMod q)).val : ℝ) / (q : ℝ) :=
              div_pos (by exact_mod_cast hval_pos) hqpos
            have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
            have hk1 : (k : ℝ) < 1 := by linarith
            have hk0' : (0 : ℤ) < k := by exact_mod_cast hk0
            have hk1' : k < (1 : ℤ) := by exact_mod_cast hk1
            omega
          have hshift : ZMod.stdAddChar ((u : ZMod q) - (v : ZMod q)) *
              (∑ a : ZMod q, ZMod.stdAddChar (a * ((u : ZMod q) - (v : ZMod q)))) =
              ∑ a : ZMod q, ZMod.stdAddChar (a * ((u : ZMod q) - (v : ZMod q))) := by
            rw [Finset.mul_sum]
            have h1 : (∑ a : ZMod q, ZMod.stdAddChar ((u : ZMod q) - (v : ZMod q)) *
                ZMod.stdAddChar (a * ((u : ZMod q) - (v : ZMod q)))) =
                ∑ a : ZMod q, ZMod.stdAddChar ((1 + a) * ((u : ZMod q) - (v : ZMod q))) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [add_mul, one_mul, AddChar.map_add_eq_mul]
            rw [h1]
            exact Equiv.sum_comp (Equiv.addLeft (1 : ZMod q))
              (fun a : ZMod q => ZMod.stdAddChar (a * ((u : ZMod q) - (v : ZMod q))))
          have hzero : (ZMod.stdAddChar ((u : ZMod q) - (v : ZMod q)) - 1) *
              (∑ a : ZMod q, ZMod.stdAddChar (a * ((u : ZMod q) - (v : ZMod q)))) = 0 := by
            rw [sub_mul, one_mul, hshift, sub_self]
          exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hchar_ne)
      simp only [horth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
  -- Step 4: evaluate ∑ u : (ZMod q)ˣ, ‖H u‖^2 = (1 / φ(q)) * ∑ χ, ‖c χ‖^2
  have hC2 :
      (∑ u : (ZMod q)ˣ, ((‖H u‖ ^ 2 : ℝ) : ℂ)) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, ((‖c χ‖ ^ 2 : ℝ) : ℂ) := by
    have hnormSq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnormSq]
    have hHconj (u : (ZMod q)ˣ) :
        starRingEnd ℂ (H u) =
          (∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q) * starRingEnd ℂ (c χ)) / (q.totient : ℂ) := by
      simp [H, map_div₀, map_sum, map_mul, Complex.conj_natCast]
    have hstep :
        (∑ u : (ZMod q)ˣ, H u * starRingEnd ℂ (H u)) =
        ((q.totient : ℂ) ^ 2)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q, ∑ χ' : DirichletCharacter ℂ q,
            (c χ * starRingEnd ℂ (c χ')) *
              ∑ u : (ZMod q)ˣ, starRingEnd ℂ (χ (u : ZMod q)) * χ' (u : ZMod q) := by
      simp_rw [hHconj, H, div_mul_div_comm, ← sq, ← Finset.sum_div, div_eq_inv_mul]
      congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun χ' _ => ?_
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    rw [hstep]
    have horth_mul (χ χ' : DirichletCharacter ℂ q) :
        (∑ u : (ZMod q)ˣ, starRingEnd ℂ (χ (u : ZMod q)) * χ' (u : ZMod q)) =
        if χ = χ' then (q.totient : ℂ) else 0 := by
      have hterm (u : (ZMod q)ˣ) :
          starRingEnd ℂ (χ (u : ZMod q)) * χ' (u : ZMod q) = (χ⁻¹ * χ') (u : ZMod q) := by
        rw [MulChar.mul_apply]
        congr 1
        have hmul : χ (u : ZMod q) * χ⁻¹ (u : ZMod q) = 1 := by
          rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (Units.isUnit u)]
        have hnorm : ‖χ (u : ZMod q)‖ = 1 := by
          have h1 : ‖χ (u : ZMod q)‖ ≤ 1 := χ.norm_le_one _
          have h2 : ‖χ⁻¹ (u : ZMod q)‖ ≤ 1 := χ⁻¹.norm_le_one _
          have h3 : ‖χ (u : ZMod q)‖ * ‖χ⁻¹ (u : ZMod q)‖ = 1 := by
            rw [← norm_mul, hmul, norm_one]
          nlinarith [norm_nonneg (χ (u : ZMod q)), norm_nonneg (χ⁻¹ (u : ZMod q))]
        have hconj : χ (u : ZMod q) * starRingEnd ℂ (χ (u : ZMod q)) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
        exact (mul_left_cancel₀ (by intro hz; rw [hz, zero_mul] at hmul; exact zero_ne_one hmul)
          (hmul.trans hconj.symm)).symm
      simp_rw [hterm]
      by_cases h : χ = χ'
      · subst h
        simp [ZMod.card_units_eq_totient]
      · rw [ite_eq_right h]
        have hne1 : χ⁻¹ * χ' ≠ 1 := by
          intro h1
          exact h (inv_mul_eq_one.mp h1)
        -- Sum of nontrivial character over units is 0
        have hfull := MulChar.sum_eq_zero_of_ne_one hne1
        have hsplit : (∑ x : ZMod q, (χ⁻¹ * χ') x) =
            ∑ u : (ZMod q)ˣ, (χ⁻¹ * χ') (u : ZMod q) := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (fun u : (ZMod q)ˣ => (u : ZMod q)) Finset.univ))]
          · rw [Finset.sum_image (fun a _ b _ hab => Units.ext hab)]
          · intro x _ hx
            simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hx
            exact MulChar.map_nonunit _ (fun ⟨u, hu⟩ => hx u hu)
        rw [← hsplit]
        exact hfull
    simp only [horth_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    field_simp [hφ_ne]
  have hC :
      ((∑ a : ZMod q,
        ‖∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q)) * H u‖ ^ 2 : ℝ) : ℂ) =
      ((((q : ℝ) / (q.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ q, ‖c χ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [← Complex.ofReal_pow]
    rw [hC1, hC2]
    field_simp [hφ_ne]
  exact_mod_cast hC

private lemma integral_inv_wLine_sq_le_four {N ξ : ℝ} (hN : 1 ≤ N) (hξ : 0 < ξ) :
    ∫ u in -ξ..ξ, ‖(wLine N u)⁻¹‖ ^ 2 ≤ 4 * N := by
  have hN0 : 0 < N := by linarith
  have hw_cont : Continuous (fun u : ℝ => ‖(wLine N u)⁻¹‖ ^ 2) := by
    have hw : Continuous (fun u : ℝ => wLine N u) := by
      unfold wLine
      exact continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    exact ((hw.inv₀ (fun u => wLine_ne_zero hN0 u)).norm).pow 2
  have hpt_inv (u : ℝ) : ‖(wLine N u)⁻¹‖ ^ 2 ≤ N ^ 2 := by
    rw [norm_inv, inv_pow]
    have hge := norm_wLine_ge_inv hN0 u
    have h1 : (N⁻¹) ^ 2 ≤ ‖wLine N u‖ ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
    rw [inv_le_comm₀ (pow_pos (lt_of_lt_of_le (inv_pos.mpr hN0) hge) 2) (by positivity)]
    simpa [inv_pow] using h1
  by_cases hsmall : ξ ≤ 1 / N
  · have hle := intervalIntegral.integral_mono_on (by linarith : -ξ ≤ ξ)
      (hw_cont.intervalIntegrable (μ := volume) _ _) (intervalIntegrable_const (μ := volume)) (fun u _ => hpt_inv u)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have h1 : (ξ - -ξ) * N ^ 2 ≤ 2 * N := by
      have : 2 * ξ * N ^ 2 ≤ 2 * (1 / N) * N ^ 2 := by nlinarith
      have h2 : 2 * (1 / N) * N ^ 2 = 2 * N := by field_simp [hN0.ne']
      linarith
    linarith
  · push_neg at hsmall
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hw_cont.intervalIntegrable (μ := volume) (-ξ) (-(1 / N)))
      (hw_cont.intervalIntegrable (μ := volume) (-(1 / N)) (1 / N))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hw_cont.intervalIntegrable (μ := volume) (-ξ) (1 / N))
      (hw_cont.intervalIntegrable (μ := volume) (1 / N) ξ)
    have hmid : ∫ u in -(1 / N)..(1 / N), ‖(wLine N u)⁻¹‖ ^ 2 ≤ 2 * N := by
      have hle := intervalIntegral.integral_mono_on (by linarith [show (0 : ℝ) < 1 / N by positivity] : -(1 / N) ≤ 1 / N)
        (hw_cont.intervalIntegrable (μ := volume) _ _) (intervalIntegrable_const (μ := volume)) (fun u _ => hpt_inv u)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have h2 : (1 / N - -(1 / N)) * N ^ 2 = 2 * N := by field_simp [hN0.ne']; ring
      linarith
    have htail_pos : ∫ u in (1 / N)..ξ, ‖(wLine N u)⁻¹‖ ^ 2 ≤ N := by
      have hpt_u : ∀ u ∈ Set.Icc (1 / N) ξ, ‖(wLine N u)⁻¹‖ ^ 2 ≤ u ^ (-2 : ℤ) := by
        intro u hu
        have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu.1
        rw [norm_inv, inv_pow, zpow_neg, zpow_two]
        have hge := norm_wLine_ge_two_pi_abs N u
        rw [abs_of_pos hu0] at hge
        have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        have hu_le : u ≤ ‖wLine N u‖ := by nlinarith
        have hsq : u ^ 2 ≤ ‖wLine N u‖ ^ 2 := pow_le_pow_left₀ hu0.le hu_le 2
        simpa [sq] using (inv_le_inv₀ (pow_pos (lt_of_lt_of_le hu0 hu_le) 2) (pow_pos hu0 2)).mpr hsq
      have h0_not_mem : (0 : ℝ) ∉ Set.uIcc (1 / N) ξ := by
        rw [Set.uIcc_of_le hsmall.le]
        rintro ⟨h1, _⟩
        linarith [show (0 : ℝ) < 1 / N by positivity]
      have hdom : IntervalIntegrable (fun u : ℝ => u ^ (-2 : ℤ)) volume (1 / N) ξ :=
        intervalIntegral.intervalIntegrable_zpow (Or.inr h0_not_mem)
      have hmono := intervalIntegral.integral_mono_on hsmall.le
        (hw_cont.intervalIntegrable (μ := volume) _ _) hdom hpt_u
      have hval : ∫ u in (1 / N)..ξ, u ^ (-2 : ℤ) = N - ξ⁻¹ := by
        rw [integral_zpow (Or.inr ⟨by norm_num, h0_not_mem⟩)]
        have h1 : (-2 : ℤ) + 1 = -1 := by norm_num
        rw [h1]
        simp only [zpow_neg_one, Int.cast_neg, div_neg, div_one, one_div, inv_inv]
        ring
      linarith [inv_pos.mpr hξ]
    have hneg_eq : ∫ u in -ξ..-(1 / N), ‖(wLine N u)⁻¹‖ ^ 2 =
        ∫ u in (1 / N)..ξ, ‖(wLine N u)⁻¹‖ ^ 2 := by
      rw [← intervalIntegral.integral_comp_neg (a := 1 / N) (b := ξ)]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [wLine_neg, ← map_inv₀, RCLike.norm_conj]
    linarith

private lemma continuous_mangoldt_series_shift (N α : ℝ) (hN : 1 ≤ N) :
    Continuous (fun u : ℝ =>
      positiveFrequencySeries (mangoldtWeight N) ((u + α : ℝ) : AddCircle (1 : ℝ))) := by
  have h1 : Continuous (positiveFrequencySeries (mangoldtWeight N)) :=
    series_continuous (mangoldtWeight_summable hN)
  have h2 : Continuous (fun u : ℝ => ((u + α : ℝ) : AddCircle (1 : ℝ))) :=
    (QuotientAddGroup.continuous_mk).comp (continuous_id.add continuous_const)
  exact h1.comp h2

private lemma integral_mangoldt_series_shift_le {N : ℝ} (hN : 3 ≤ N) (α ξ : ℝ)
    (hξ0 : 0 < ξ) (hξ2 : ξ ≤ 2) :
    ∫ u in -ξ..ξ,
      ‖positiveFrequencySeries (mangoldtWeight N) ((u + α : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤
      4 * ((Real.log N + 2) ^ 2 * (N + 1)) := by
  have hN1 : 1 ≤ N := by linarith
  let f : AddCircle (1 : ℝ) → ℝ := fun x => ‖positiveFrequencySeries (mangoldtWeight N) x‖ ^ 2
  have hf_cont : Continuous f :=
    ((series_continuous (mangoldtWeight_summable hN1)).norm).pow 2
  have hper : Function.Periodic (fun u : ℝ => f ((u + α : ℝ) : AddCircle (1 : ℝ))) 1 := by
    intro u
    change f (((u + 1) + α : ℝ) : AddCircle (1 : ℝ)) = f ((u + α : ℝ) : AddCircle (1 : ℝ))
    have heq : (((u + 1) + α : ℝ) : AddCircle (1 : ℝ)) = ((u + α : ℝ) : AddCircle (1 : ℝ)) := by
      have : (u + 1) + α = (u + α) + 1 := by ring
      rw [this]
      simpa using AddCircle.coe_add_period (1 : ℝ) (u + α)
    rw [heq]
  have hunit (a : ℝ) :
      ∫ u in a..(a + 1), f ((u + α : ℝ) : AddCircle (1 : ℝ)) =
      ∫ x : AddCircle (1 : ℝ), f x ∂haarAddCircle := by
    have h1 := hper.intervalIntegral_add_eq a (-α)
    rw [h1]
    have h2 : ∫ u in (-α)..(-α + 1), f ((u + α : ℝ) : AddCircle (1 : ℝ)) =
        ∫ v in (0 : ℝ)..1, f (v : AddCircle (1 : ℝ)) := by
      rw [intervalIntegral.integral_comp_add_right (fun v => f (v : AddCircle (1 : ℝ))) α]
      norm_num
    rw [h2]
    haveI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have h3 := AddCircle.integral_preimage (T := (1 : ℝ)) (t := (0 : ℝ)) (f := f)
    have hvol : (volume : Measure (AddCircle (1 : ℝ))) = haarAddCircle := by
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    rw [← hvol]
    simpa [zero_add] using h3
  have hle_two :
      ∫ u in -ξ..ξ, f ((u + α : ℝ) : AddCircle (1 : ℝ)) ≤
      ∫ u in (-2 : ℝ)..2, f ((u + α : ℝ) : AddCircle (1 : ℝ)) := by
    have hcf : Continuous (fun u : ℝ => f ((u + α : ℝ) : AddCircle (1 : ℝ))) :=
      hf_cont.comp ((QuotientAddGroup.continuous_mk).comp (continuous_id.add continuous_const))
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcf.intervalIntegrable (μ := volume) (-2) (-ξ)) (hcf.intervalIntegrable (μ := volume) (-ξ) ξ)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcf.intervalIntegrable (μ := volume) (-2) ξ) (hcf.intervalIntegrable (μ := volume) ξ 2)
    have ha : 0 ≤ ∫ u in (-2 : ℝ)..(-ξ), f ((u + α : ℝ) : AddCircle (1 : ℝ)) :=
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
    have hb : 0 ≤ ∫ u in ξ..2, f ((u + α : ℝ) : AddCircle (1 : ℝ)) :=
      intervalIntegral.integral_nonneg hξ2 (fun _ _ => sq_nonneg _)
    linarith
  have hfour :
      ∫ u in (-2 : ℝ)..2, f ((u + α : ℝ) : AddCircle (1 : ℝ)) =
      4 * ∫ x : AddCircle (1 : ℝ), f x ∂haarAddCircle := by
    have hcf : Continuous (fun u : ℝ => f ((u + α : ℝ) : AddCircle (1 : ℝ))) :=
      hf_cont.comp ((QuotientAddGroup.continuous_mk).comp (continuous_id.add continuous_const))
    have s1 := intervalIntegral.integral_add_adjacent_intervals
      (hcf.intervalIntegrable (μ := volume) (-2) (-1)) (hcf.intervalIntegrable (μ := volume) (-1) 0)
    have s2 := intervalIntegral.integral_add_adjacent_intervals
      (hcf.intervalIntegrable (μ := volume) (-2) 0) (hcf.intervalIntegrable (μ := volume) 0 1)
    have s3 := intervalIntegral.integral_add_adjacent_intervals
      (hcf.intervalIntegrable (μ := volume) (-2) 1) (hcf.intervalIntegrable (μ := volume) 1 2)
    have u1 := hunit (-2)
    have u2 := hunit (-1)
    have u3 := hunit 0
    have u4 := hunit 1
    norm_num at u1 u2 u3 u4
    simp only [QuotientAddGroup.mk_add] at s1 s2 s3 ⊢
    linarith
  have henergy := mangoldt_series_energy hN1
  dsimp only [f] at hle_two hfour ⊢
  linarith


private lemma intervalIntegral_finset_sum_local {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ u in a..b, ∑ i ∈ s, f i u = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun u => ∑ j ∈ s, f j u) volume a b := by
      convert IntervalIntegrable.sum s (fun j hj => hf j (Finset.mem_insert_of_mem hj)) using 1
      ext u; simp
    rw [intervalIntegral.integral_add h1 h2, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

/-- Lemma 5 (Additive Grid L2 Bound): for `3 ≤ N`, `1 ≤ q ≤ N`, `0 < ξ ≤ 2`,
the L2 error of `F(a/q + u) - (c_q(a)/φ(q)) / w(u)` summed over `a mod q` is
`O(q * N * ξ * (log(3N))^2)`. -/
theorem lemma5_additive_grid_l2
    (hGRH : ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → ψ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (N ξ : ℝ),
      3 ≤ N → (q : ℝ) ≤ N → 0 < ξ → ξ ≤ 2 →
      ∑ a ∈ Finset.range q,
        ∫ u in -ξ..ξ,
          ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
            ramanujanCoeff q a * (wLine N u)⁻¹‖ ^ 2 ≤
        C * (q : ℝ) * N * ξ * (Real.log (3 * N)) ^ 2 := by
  obtain ⟨Cc, hCc, hchar⟩ := any_char_l2 hGRH
  refine ⟨max (2 * Cc + 1000) 400, by positivity, ?_⟩
  intro q _ N ξ hN hqN hξ0 hξ2
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hφ_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hlog2 : 2 ≤ Real.log (3 * N) := log_three_N_ge_two hN
  by_cases hhalf : ξ ≤ 1 / 2
  · -- Range 0 < ξ ≤ 1/2 via Parseval + any_char_l2
    have hpt (u : ℝ) :
        ∑ a ∈ Finset.range q,
          ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
            ramanujanCoeff q a * (wLine N u)⁻¹‖ ^ 2 ≤
        2 * (q : ℝ) * (badMass q N) ^ 2 +
        2 * ((q : ℝ) / (q.totient : ℝ)) *
          ∑ χ : DirichletCharacter ℂ q,
            ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2 := by
      let c : DirichletCharacter ℂ q → ℂ := fun χ =>
        smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)
      have hterm (a : ℕ) :
          ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
            ramanujanCoeff q a * (wLine N u)⁻¹‖ ^ 2 ≤
          2 * (badMass q N) ^ 2 +
          2 * ‖∑ χ : DirichletCharacter ℂ q,
            charCoefficient (fun v : (ZMod q)ˣ => rationalAdditivePhase q a v) χ * c χ‖ ^ 2 := by
        have hloc := local_mangoldt_sum N u q a
        have harc : arcCenter (q, a) = (a : ℝ) / (q : ℝ) := rfl
        rw [harc] at hloc
        have hexp := rational_expansion_error q (rationalAdditivePhase q a)
          (norm_rationalAdditivePhase q a) hN1 (arcDampedWeight (wLine N u))
          (norm_arcDampedWeight N u)
        have hw_eq : wLine N u = ((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I := rfl
        rw [hw_eq] at hexp
        rw [← hloc] at hexp
        rw [← hw_eq] at hexp
        have hchar_eq :
            (∑ χ : DirichletCharacter ℂ q,
              charCoefficient (fun v : (ZMod q)ˣ => rationalAdditivePhase q a v) χ *
                sequenceTwist χ (arcDampedWeight (wLine N u))) -
            ramanujanCoeff q a * (wLine N u)⁻¹ =
            ∑ χ : DirichletCharacter ℂ q,
              charCoefficient (fun v : (ZMod q)ˣ => rationalAdditivePhase q a v) χ * c χ := by
          have hpole : ramanujanCoeff q a * (wLine N u)⁻¹ =
              ∑ χ : DirichletCharacter ℂ q,
                charCoefficient (fun v : (ZMod q)ˣ => rationalAdditivePhase q a v) χ *
                  (if χ = 1 then (wLine N u)⁻¹ else 0) := by
            simp [ramanujanCoeff]
          rw [hpole, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [← smoothedTwist_eq_sequenceTwist]
          dsimp only [c]
          ring
        set A := positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
          ∑ χ : DirichletCharacter ℂ q,
            charCoefficient (fun v : (ZMod q)ˣ => rationalAdditivePhase q a v) χ *
              sequenceTwist χ (arcDampedWeight (wLine N u))
        set B := ∑ χ : DirichletCharacter ℂ q,
          charCoefficient (fun v : (ZMod q)ˣ => rationalAdditivePhase q a v) χ * c χ
        have hsplit : positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
            ramanujanCoeff q a * (wLine N u)⁻¹ = A + B := by
          dsimp only [A]
          rw [← hchar_eq]
          ring
        rw [hsplit]
        have htri : ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le A B
        have hsq : ‖A + B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
          have h1 : ‖A + B‖ ^ 2 ≤ (‖A‖ + ‖B‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖A‖ - ‖B‖)]
        have hA2 : ‖A‖ ^ 2 ≤ (badMass q N) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hexp 2
        linarith
      calc ∑ a ∈ Finset.range q,
            ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
              ramanujanCoeff q a * (wLine N u)⁻¹‖ ^ 2
          ≤ ∑ a ∈ Finset.range q,
              (2 * (badMass q N) ^ 2 +
              2 * ‖∑ χ : DirichletCharacter ℂ q,
                charCoefficient (fun v : (ZMod q)ˣ => rationalAdditivePhase q a v) χ * c χ‖ ^ 2) :=
            Finset.sum_le_sum (fun a _ => hterm a)
        _ = 2 * (q : ℝ) * (badMass q N) ^ 2 +
            2 * ∑ a ∈ Finset.range q,
              ‖∑ χ : DirichletCharacter ℂ q,
                charCoefficient (fun v : (ZMod q)ˣ => rationalAdditivePhase q a v) χ * c χ‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← Finset.mul_sum]
            ring
        _ = 2 * (q : ℝ) * (badMass q N) ^ 2 +
            2 * ((q : ℝ) / (q.totient : ℝ)) *
              ∑ χ : DirichletCharacter ℂ q, ‖c χ‖ ^ 2 := by
            rw [additive_multiplicative_parseval q c]; ring
    -- Integrate over [-ξ, ξ]
    have hcont_a (a : ℕ) : Continuous (fun u : ℝ =>
        ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
          ramanujanCoeff q a * (wLine N u)⁻¹‖ ^ 2) := by
      have h1 := continuous_mangoldt_series_shift N ((a : ℝ) / (q : ℝ)) hN1
      have hw : Continuous (fun u : ℝ => wLine N u) := by
        unfold wLine
        exact continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
      have h2 : Continuous (fun u : ℝ => ramanujanCoeff q a * (wLine N u)⁻¹) :=
        continuous_const.mul (hw.inv₀ (fun u => wLine_ne_zero hN0 u))
      exact ((h1.sub h2).norm).pow 2
    have hLHS_eq :
        ∑ a ∈ Finset.range q,
          ∫ u in -ξ..ξ,
            ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
              ramanujanCoeff q a * (wLine N u)⁻¹‖ ^ 2 =
        ∫ u in -ξ..ξ,
          ∑ a ∈ Finset.range q,
            ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
              ramanujanCoeff q a * (wLine N u)⁻¹‖ ^ 2 := by
      symm
      exact intervalIntegral_finset_sum_local _ _ (fun a _ => (hcont_a a).intervalIntegrable (μ := volume) _ _)
    have hRHS_int : IntervalIntegrable (fun u : ℝ =>
        2 * (q : ℝ) * (badMass q N) ^ 2 +
        2 * ((q : ℝ) / (q.totient : ℝ)) *
          ∑ χ : DirichletCharacter ℂ q,
            ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2)
        volume (-ξ) ξ := by
      refine (intervalIntegrable_const (μ := volume)).add ?_
      refine IntervalIntegrable.const_mul ?_ _
      have hsum_eq : (fun u : ℝ => ∑ χ : DirichletCharacter ℂ q,
          ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2) =
          ∑ χ : DirichletCharacter ℂ q, (fun u : ℝ =>
          ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2) := by
        ext u; simp
      rw [hsum_eq]
      exact IntervalIntegrable.sum Finset.univ
        (fun χ _ => (continuous_twist_diff_sq χ hN1).intervalIntegrable (μ := volume) (-ξ) ξ)
    have hLHS_int : IntervalIntegrable (fun u : ℝ =>
        ∑ a ∈ Finset.range q,
          ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
            ramanujanCoeff q a * (wLine N u)⁻¹‖ ^ 2) volume (-ξ) ξ := by
      convert IntervalIntegrable.sum (Finset.range q) (fun a _ => (hcont_a a).intervalIntegrable (μ := volume) (-ξ) ξ) using 1
      ext u; simp
    have hsum_chi_int : IntervalIntegrable (fun u : ℝ =>
        ∑ χ : DirichletCharacter ℂ q,
          ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2) volume (-ξ) ξ := by
      have hsum_eq : (fun u : ℝ => ∑ χ : DirichletCharacter ℂ q,
          ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2) =
          ∑ χ : DirichletCharacter ℂ q, (fun u : ℝ =>
          ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2) := by
        ext u; simp
      rw [hsum_eq]
      exact IntervalIntegrable.sum Finset.univ
        (fun χ _ => (continuous_twist_diff_sq χ hN1).intervalIntegrable (μ := volume) (-ξ) ξ)
    have hint_mono := intervalIntegral.integral_mono_on (by linarith : -ξ ≤ ξ)
      hLHS_int hRHS_int (fun u _ => hpt u)
    rw [intervalIntegral.integral_add (intervalIntegrable_const (μ := volume)) (hsum_chi_int.const_mul _),
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral_finset_sum_local Finset.univ _ (fun χ _ => (continuous_twist_diff_sq χ hN1).intervalIntegrable (μ := volume) _ _)] at hint_mono
    -- Bound ∑ χ ∫ ...
    have hsum_char :
        ∑ χ : DirichletCharacter ℂ q,
          ∫ u in -ξ..ξ,
            ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2 ≤
        (q.totient : ℝ) * (Cc * (N * ξ) * (Real.log (3 * N)) ^ 2) := by
      calc ∑ χ : DirichletCharacter ℂ q,
            ∫ u in -ξ..ξ,
              ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2
          ≤ ∑ _χ : DirichletCharacter ℂ q, Cc * (N * ξ) * (Real.log (3 * N)) ^ 2 :=
            Finset.sum_le_sum (fun χ _ => hchar q χ N ξ hN hqN hξ0 hhalf)
        _ = (Fintype.card (DirichletCharacter ℂ q) : ℝ) * (Cc * (N * ξ) * (Real.log (3 * N)) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (q.totient : ℝ) * (Cc * (N * ξ) * (Real.log (3 * N)) ^ 2) := by
            have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
              rw [← Nat.card_eq_fintype_card,
                DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
            rw [hc]
    -- Bound badMass term
    have hbad : badMass q N ≤ 3 * (Real.log (3 * N)) ^ 2 := by
      have hb := badMass_bound q hN1
      have hlog2' : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlogq : Real.log (q : ℝ) ≤ Real.log (3 * N) :=
        Real.log_le_log hq0 (by linarith)
      have hlogN1 : Real.log N + 1 ≤ 3 / 2 * Real.log (3 * N) := by
        have h1 : Real.log N ≤ Real.log (3 * N) := Real.log_le_log hN0 (by linarith)
        linarith
      have hdiv : Real.log (q : ℝ) / Real.log 2 ≤ 2 * Real.log (3 * N) := by
        rw [div_le_iff₀ (Real.log_pos (by norm_num))]
        nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast q.pos_of_neZero)]
      have hmul := mul_le_mul hdiv hlogN1 (by linarith [Real.log_nonneg hN1]) (by linarith [log_three_N_ge_two hN])
      linarith
    have hbad_nonneg : 0 ≤ badMass q N := by
      unfold badMass
      exact tsum_nonneg fun n => by split_ifs <;> positivity [vonMangoldt_nonneg (n := n)]
    have hbad_term : (ξ - -ξ) * (2 * (q : ℝ) * (badMass q N) ^ 2) ≤
        1000 * (q : ℝ) * N * ξ * (Real.log (3 * N)) ^ 2 := by
      have hb2 : (badMass q N) ^ 2 ≤ 9 * (Real.log (3 * N)) ^ 4 := by
        calc (badMass q N) ^ 2 ≤ (3 * (Real.log (3 * N)) ^ 2) ^ 2 :=
              pow_le_pow_left₀ hbad_nonneg hbad 2
          _ = 9 * (Real.log (3 * N)) ^ 4 := by ring
      have hl4 : (Real.log (3 * N)) ^ 4 ≤ 12 * N * (Real.log (3 * N)) ^ 2 := by
        calc (Real.log (3 * N)) ^ 4 = (Real.log (3 * N)) ^ 2 * (Real.log (3 * N)) ^ 2 := by ring
          _ ≤ (12 * N) * (Real.log (3 * N)) ^ 2 :=
              mul_le_mul_of_nonneg_right (log_sq_le_twelve_mul hN) (sq_nonneg _)
      have h4 : (ξ - -ξ) * (2 * (q : ℝ) * (badMass q N) ^ 2) ≤
          432 * (q : ℝ) * N * ξ * (Real.log (3 * N)) ^ 2 := by
        have : 0 ≤ (q : ℝ) * ξ := by positivity
        nlinarith
      have hNN : 0 ≤ (q : ℝ) * N * ξ * (Real.log (3 * N)) ^ 2 := by positivity
      nlinarith
    have hchar_term :
        2 * ((q : ℝ) / (q.totient : ℝ)) *
          (∑ χ : DirichletCharacter ℂ q,
            ∫ u in -ξ..ξ,
              ‖smoothedTwist χ (wLine N u) - (if χ = 1 then (wLine N u)⁻¹ else 0)‖ ^ 2) ≤
        2 * Cc * (q : ℝ) * N * ξ * (Real.log (3 * N)) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsum_char (by positivity : 0 ≤ 2 * ((q : ℝ) / (q.totient : ℝ)))
      have hsimp : 2 * ((q : ℝ) / (q.totient : ℝ)) *
          ((q.totient : ℝ) * (Cc * (N * ξ) * (Real.log (3 * N)) ^ 2)) =
          2 * Cc * (q : ℝ) * N * ξ * (Real.log (3 * N)) ^ 2 := by
        field_simp [hφ_pos.ne']
      linarith
    have hmax : 2 * Cc + 1000 ≤ max (2 * Cc + 1000) 400 := le_max_left _ _
    have hNN : 0 ≤ (q : ℝ) * N * ξ * (Real.log (3 * N)) ^ 2 := by positivity
    rw [hLHS_eq]
    nlinarith
  · -- Range 1/2 < ξ ≤ 2 via periodicity + Parseval for Ramanujan sum
    push_neg at hhalf
    have hsplit_a (a : ℕ) :
        ∫ u in -ξ..ξ,
          ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
            ramanujanCoeff q a * (wLine N u)⁻¹‖ ^ 2 ≤
        2 * (∫ u in -ξ..ξ,
          ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) +
        2 * ‖ramanujanCoeff q a‖ ^ 2 * (∫ u in -ξ..ξ, ‖(wLine N u)⁻¹‖ ^ 2) := by
      have h1 := continuous_mangoldt_series_shift N ((a : ℝ) / (q : ℝ)) hN1
      have hw : Continuous (fun u : ℝ => wLine N u) := by
        unfold wLine
        exact continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
      have h2 : Continuous (fun u : ℝ => ramanujanCoeff q a * (wLine N u)⁻¹) :=
        continuous_const.mul (hw.inv₀ (fun u => wLine_ne_zero hN0 u))
      have hc1 : Continuous (fun u : ℝ =>
          ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
            ramanujanCoeff q a * (wLine N u)⁻¹‖ ^ 2) := ((h1.sub h2).norm).pow 2
      have hc2 : Continuous (fun u : ℝ =>
          2 * ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) :=
        ((h1.norm).pow 2).const_mul 2
      have hc3 : Continuous (fun u : ℝ =>
          2 * ‖ramanujanCoeff q a‖ ^ 2 * ‖(wLine N u)⁻¹‖ ^ 2) :=
        (((hw.inv₀ (fun u => wLine_ne_zero hN0 u)).norm).pow 2).const_mul _
      have hmono := intervalIntegral.integral_mono_on (by linarith : -ξ ≤ ξ)
        (hc1.intervalIntegrable (μ := volume) _ _) ((hc2.intervalIntegrable (μ := volume) _ _).add (hc3.intervalIntegrable (μ := volume) _ _))
        (fun u _ => by
          set A := positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))
          set B := ramanujanCoeff q a * (wLine N u)⁻¹
          have htri : ‖A - B‖ ≤ ‖A‖ + ‖B‖ := norm_sub_le A B
          have hsq : ‖A - B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
            have h' : ‖A - B‖ ^ 2 ≤ (‖A‖ + ‖B‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
            nlinarith [sq_nonneg (‖A‖ - ‖B‖)]
          have hB : ‖B‖ ^ 2 = ‖ramanujanCoeff q a‖ ^ 2 * ‖(wLine N u)⁻¹‖ ^ 2 := by
            dsimp only [B]; rw [norm_mul, mul_pow]
          linarith)
      rw [intervalIntegral.integral_add (hc2.intervalIntegrable (μ := volume) _ _) (hc3.intervalIntegrable (μ := volume) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
      exact hmono
    -- Sum of ‖ramanujanCoeff q a‖^2 = q / φ(q) ≤ q
    have hram_sum : ∑ a ∈ Finset.range q, ‖ramanujanCoeff q a‖ ^ 2 = (q : ℝ) / (q.totient : ℝ) := by
      have hp := additive_multiplicative_parseval q (fun χ => if χ = 1 then (1 : ℂ) else 0)
      have hlhs : ∑ a ∈ Finset.range q,
          ‖∑ χ : DirichletCharacter ℂ q,
            charCoefficient (fun u : (ZMod q)ˣ => rationalAdditivePhase q a u) χ *
              (if χ = 1 then (1 : ℂ) else 0)‖ ^ 2 =
          ∑ a ∈ Finset.range q, ‖ramanujanCoeff q a‖ ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [ramanujanCoeff]
      have hrhs : ∑ χ : DirichletCharacter ℂ q, ‖if χ = 1 then (1 : ℂ) else 0‖ ^ 2 = 1 := by
        have hterm (χ : DirichletCharacter ℂ q) :
            ‖if χ = 1 then (1 : ℂ) else 0‖ ^ 2 = if χ = 1 then (1 : ℝ) else 0 := by
          split_ifs <;> simp
        simp_rw [hterm]
        simp
      rw [hlhs, hrhs, mul_one] at hp
      exact hp
    have hram_le : ∑ a ∈ Finset.range q, ‖ramanujanCoeff q a‖ ^ 2 ≤ (q : ℝ) := by
      rw [hram_sum]
      exact div_le_self hq0.le (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))
    -- Sum of F^2 integrals
    have hF_sum : ∑ a ∈ Finset.range q,
        ∫ u in -ξ..ξ,
          ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤
        (q : ℝ) * (4 * ((Real.log N + 2) ^ 2 * (N + 1))) := by
      calc ∑ a ∈ Finset.range q,
            ∫ u in -ξ..ξ,
              ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ ^ 2
          ≤ ∑ _a ∈ Finset.range q, 4 * ((Real.log N + 2) ^ 2 * (N + 1)) :=
            Finset.sum_le_sum (fun a _ => integral_mangoldt_series_shift_le hN ((a : ℝ) / (q : ℝ)) ξ hξ0 hξ2)
        _ = (q : ℝ) * (4 * ((Real.log N + 2) ^ 2 * (N + 1))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hw_int : ∫ u in -ξ..ξ, ‖(wLine N u)⁻¹‖ ^ 2 ≤ 4 * N := integral_inv_wLine_sq_le_four hN1 hξ0
    have hw_nonneg : 0 ≤ ∫ u in -ξ..ξ, ‖(wLine N u)⁻¹‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
    have hsum_le :
        ∑ a ∈ Finset.range q,
          ∫ u in -ξ..ξ,
            ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
              ramanujanCoeff q a * (wLine N u)⁻¹‖ ^ 2 ≤
        2 * ((q : ℝ) * (4 * ((Real.log N + 2) ^ 2 * (N + 1)))) + 2 * (q : ℝ) * (4 * N) := by
      calc ∑ a ∈ Finset.range q,
            ∫ u in -ξ..ξ,
              ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
                ramanujanCoeff q a * (wLine N u)⁻¹‖ ^ 2
          ≤ ∑ a ∈ Finset.range q,
              (2 * (∫ u in -ξ..ξ,
                ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) +
              2 * ‖ramanujanCoeff q a‖ ^ 2 * (∫ u in -ξ..ξ, ‖(wLine N u)⁻¹‖ ^ 2)) :=
            Finset.sum_le_sum (fun a _ => hsplit_a a)
        _ = 2 * (∑ a ∈ Finset.range q,
              ∫ u in -ξ..ξ,
                ‖positiveFrequencySeries (mangoldtWeight N) ((u + (a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) +
            2 * (∑ a ∈ Finset.range q, ‖ramanujanCoeff q a‖ ^ 2) *
              (∫ u in -ξ..ξ, ‖(wLine N u)⁻¹‖ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ 2 * ((q : ℝ) * (4 * ((Real.log N + 2) ^ 2 * (N + 1)))) +
            2 * (q : ℝ) * (4 * N) := by
            have h1 := mul_le_mul_of_nonneg_left hF_sum (by norm_num : (0 : ℝ) ≤ 2)
            have h2 : 2 * (∑ a ∈ Finset.range q, ‖ramanujanCoeff q a‖ ^ 2) *
                (∫ u in -ξ..ξ, ‖(wLine N u)⁻¹‖ ^ 2) ≤ 2 * (q : ℝ) * (4 * N) := by
              apply mul_le_mul (by linarith) hw_int hw_nonneg (by positivity)
            linarith
    have hlogN2 : Real.log N + 2 ≤ 2 * Real.log (3 * N) := by
      have h1 : Real.log N ≤ Real.log (3 * N) := Real.log_le_log hN0 (by linarith)
      linarith
    have hlogN2_sq : (Real.log N + 2) ^ 2 ≤ 4 * (Real.log (3 * N)) ^ 2 := by
      calc (Real.log N + 2) ^ 2 ≤ (2 * Real.log (3 * N)) ^ 2 :=
            pow_le_pow_left₀ (by linarith [Real.log_nonneg hN1]) hlogN2 2
        _ = 4 * (Real.log (3 * N)) ^ 2 := by ring
    have hNplus : N + 1 ≤ 2 * N := by linarith
    have h400 : 2 * ((q : ℝ) * (4 * ((Real.log N + 2) ^ 2 * (N + 1)))) + 2 * (q : ℝ) * (4 * N) ≤
        400 * (q : ℝ) * N * ξ * (Real.log (3 * N)) ^ 2 := by
      have h1 : (Real.log N + 2) ^ 2 * (N + 1) ≤ 8 * N * (Real.log (3 * N)) ^ 2 := by
        nlinarith [sq_nonneg (Real.log (3 * N))]
      have h2 : 2 * ((q : ℝ) * (4 * ((Real.log N + 2) ^ 2 * (N + 1)))) ≤
          64 * (q : ℝ) * N * (Real.log (3 * N)) ^ 2 := by
        nlinarith
      have h3 : 2 * (q : ℝ) * (4 * N) ≤ 8 * (q : ℝ) * N * (Real.log (3 * N)) ^ 2 := by
        have h1' : (1 : ℝ) ≤ (Real.log (3 * N)) ^ 2 := by nlinarith
        have hqN0 : (0 : ℝ) ≤ 8 * (q : ℝ) * N := by positivity
        nlinarith
      have h4 : 72 * (q : ℝ) * N * (Real.log (3 * N)) ^ 2 ≤
          400 * (q : ℝ) * N * ξ * (Real.log (3 * N)) ^ 2 := by
        have hNN : 0 ≤ (q : ℝ) * N * (Real.log (3 * N)) ^ 2 := by positivity
        have h72 : 72 ≤ 400 * ξ := by linarith
        nlinarith
      linarith
    have hmax : (400 : ℝ) ≤ max (2 * Cc + 1000) 400 := le_max_right _ _
    have hNN : 0 ≤ (q : ℝ) * N * ξ * (Real.log (3 * N)) ^ 2 := by positivity
    have hfin := mul_le_mul_of_nonneg_right hmax hNN
    linarith only [hsum_le, h400, hfin]

end KcDeviation
