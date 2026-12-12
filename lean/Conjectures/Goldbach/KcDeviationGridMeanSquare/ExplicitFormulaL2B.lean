import Mathlib
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.KcDeviationGridMeanSquare.OscillatoryKernel
import Conjectures.Goldbach.KcDeviationGridMeanSquare.SobolevAndMoment
import Conjectures.Goldbach.KcDeviationGridMeanSquare.ExplicitFormulaL2

namespace KcDeviation

open Real Complex MeasureTheory Set Finset Filter ArithmeticFunction DirichletCharacter
open GoldbachDensity GoldbachDensityCircle GoldbachDensityProgression
open scoped Topology Interval

noncomputable section

/-- Pointwise bound for critical-line zeros with `Im(ρ) > 0` on `t ∈ [-1/2, 3/2]`. -/
lemma zero_sum_pos_pointwise {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2)
    {N U t : ℝ} (hN : 3 ≤ N) (hU : 0 < U) (hT : 1 ≤ N * U)
    (ht1 : -1 / 2 ≤ t) (ht2 : t ≤ 3 / 2)
    (Z : Finset ℂ) (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1 ∧ χ.LFunction ρ = 0 ∧ 0 < ρ.im) :
    ‖∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ‖ ≤
      10 ^ 5 * (2 * Real.pi * U * Real.exp t) ^ (-(1 / 2 : ℝ)) * (Real.log ((q : ℝ) * 4) + 2) := by
  have hN0 : 0 < N := by linarith
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast q.pos_of_neZero
  have hy_le : yDamp (N * U) t ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hterm : ∀ ρ ∈ Z,
      ‖(analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ‖ ≤
        (analyticOrderNatAt χ.LFunction ρ : ℝ) * Real.sqrt (2 * Real.pi) *
          (2 * Real.pi * U * Real.exp t) ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi * ρ.im / 2) := by
    intro ρ hρ
    have hre : ρ.re = 1 / 2 := hGRH ρ (hZ ρ hρ).1 (hZ ρ hρ).2.1 (hZ ρ hρ).2.2.1
    have him : 0 < ρ.im := (hZ ρ hρ).2.2.2
    have hρ_eq : ρ = ((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I := by apply Complex.ext <;> simp [hre]
    unfold gammaKernel
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have hg := gamma_half_decay hre
    rw [abs_of_pos him] at hg
    have hcp : ‖(wLine N (uParam N U t)) ^ (-ρ)‖ ≤ (2 * Real.pi * U * Real.exp t) ^ (-(1 / 2 : ℝ)) := by
      rw [hρ_eq, wLine_uParam_cpow_neg hN0 hU hT ht1 ht2, norm_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have hexp_le1 : Real.exp (-ρ.im * (Real.pi / 2 - yDamp (N * U) t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [him, hy_le])
      have hpow_eq : (2 * Real.pi * U) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * t) =
          (2 * Real.pi * U * Real.exp t) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (Real.exp_pos t).le, ← Real.exp_mul]
        congr 2; ring
      rw [← hpow_eq]
      exact mul_le_of_le_one_right (by positivity) hexp_le1
    have hmul := mul_le_mul hg hcp (norm_nonneg _) (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (analyticOrderNatAt χ.LFunction ρ))
    exact hmul2.trans_eq (by ring)
  -- Bucket into unit intervals [k, k+1)
  let bucket : ℂ → ℕ := fun ρ => Nat.floor ρ.im
  let S_idx : Finset ℕ := Z.image bucket
  have hsum_le : ‖∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ‖ ≤
      Real.sqrt (2 * Real.pi) * (2 * Real.pi * U * Real.exp t) ^ (-(1 / 2 : ℝ)) *
        ∑ k ∈ S_idx, ∑ ρ ∈ Z.filter (fun ρ => bucket ρ = k),
          (analyticOrderNatAt χ.LFunction ρ : ℝ) * Real.exp (-Real.pi * (k : ℝ) / 2) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ ρ ∈ Z, ‖(analyticOrderNatAt χ.LFunction ρ : ℂ) * gammaKernel (wLine N (uParam N U t)) ρ‖
        ≤ ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) * Real.sqrt (2 * Real.pi) *
            (2 * Real.pi * U * Real.exp t) ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi * ρ.im / 2) :=
          Finset.sum_le_sum hterm
      _ = Real.sqrt (2 * Real.pi) * (2 * Real.pi * U * Real.exp t) ^ (-(1 / 2 : ℝ)) *
            ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) * Real.exp (-Real.pi * ρ.im / 2) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ρ _; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← Finset.sum_fiberwise_of_maps_to (g := bucket) (t := S_idx) (fun ρ hρ => Finset.mem_image_of_mem bucket hρ)]
          apply Finset.sum_le_sum
          intro k _
          apply Finset.sum_le_sum
          intro ρ hρ
          have hfl : Nat.floor ρ.im = k := (Finset.mem_filter.mp hρ).2
          have hle : (k : ℝ) ≤ ρ.im := by rw [← hfl]; exact Nat.floor_le (hZ ρ (Finset.mem_filter.mp hρ).1).2.2.2.le
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          apply Real.exp_le_exp.mpr
          nlinarith [Real.pi_pos]
  have hbucket_bd : ∀ k : ℕ,
      (∑ ρ ∈ Z.filter (fun ρ => bucket ρ = k), (analyticOrderNatAt χ.LFunction ρ : ℝ)) *
        Real.exp (-Real.pi * (k : ℝ) / 2) ≤
      500 * (Real.log ((q : ℝ) * 4) + 2) * Real.exp (-(k : ℝ) / 2) := by
    intro k
    have hcount := primitive_character_full_window_count χ hprim ((k : ℝ) + 1 / 2) hGRH
    have hsub : Z.filter (fun ρ => bucket ρ = k) ⊆ (finite_character_zeros_in_window χ ((k : ℝ) + 1 / 2) 1).toFinset := by
      intro ρ hρ
      have hmem := Finset.mem_filter.mp hρ
      have hz := hZ ρ hmem.1
      have hfl : Nat.floor ρ.im = k := hmem.2
      have hle1 : (k : ℝ) ≤ ρ.im := by rw [← hfl]; exact Nat.floor_le hz.2.2.2.le
      have hlt2 : ρ.im < (k : ℝ) + 1 := by rw [← hfl]; exact Nat.lt_floor_add_one _
      rw [Set.Finite.mem_toFinset]
      refine ⟨hz.1, hz.2.1, ?_, hz.2.2.1⟩
      rw [abs_le]; constructor <;> linarith
    have habs : |(k : ℝ) + 1 / 2| = (k : ℝ) + 1 / 2 := abs_of_pos (by positivity)
    rw [habs] at hcount
    have hlog_cmp : Real.log ((q : ℝ) * (2 + ((k : ℝ) + 1 / 2))) ≤ 2 * Real.log ((q : ℝ) * (2 + (k : ℝ))) := by
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hq2 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith [hq1]
      have hk2 : 2 + ((k : ℝ) + 1 / 2) ≤ (2 + (k : ℝ)) ^ 2 := by nlinarith [hk0]
      calc Real.log ((q : ℝ) * (2 + ((k : ℝ) + 1 / 2)))
          ≤ Real.log (((q : ℝ) * (2 + (k : ℝ))) ^ 2) :=
            Real.log_le_log (by positivity) (by
              calc (q : ℝ) * (2 + ((k : ℝ) + 1 / 2))
                  ≤ (q : ℝ) ^ 2 * (2 + (k : ℝ)) ^ 2 := mul_le_mul hq2 hk2 (by linarith) (by positivity)
                _ = ((q : ℝ) * (2 + (k : ℝ))) ^ 2 := by ring)
        _ = 2 * Real.log ((q : ℝ) * (2 + (k : ℝ))) := by rw [Real.log_pow]; ring
    have hconst : 10 / Real.log (23 / 22) ≤ 250 := by
      have hlog_ge : (1 / 25 : ℝ) ≤ Real.log (23 / 22) := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 22 / 23)
        rw [show Real.log (22 / 23) = -Real.log (23 / 22) by rw [← Real.log_inv]; norm_num] at this
        linarith
      rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 23 / 22))]; linarith
    have hlog_nn : 0 ≤ Real.log ((q : ℝ) * (2 + (k : ℝ))) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    have hsum_c : ∑ ρ ∈ Z.filter (fun ρ => bucket ρ = k), (analyticOrderNatAt χ.LFunction ρ : ℝ) ≤
        500 * Real.log ((q : ℝ) * (2 + (k : ℝ))) := by
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans hcount
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hlog_cmp (by positivity))
      calc _ ≤ (2 * (10 / Real.log (23 / 22))) * Real.log ((q : ℝ) * (2 + (k : ℝ))) := by linarith
        _ ≤ 500 * Real.log ((q : ℝ) * (2 + (k : ℝ))) := mul_le_mul_of_nonneg_right (by linarith) hlog_nn
    have hlap := laplace_log_damp hq1 (show (1 : ℝ) ≤ 1 by norm_num) (Nat.cast_nonneg k)
    have hexp_cmp : Real.exp (-Real.pi * (k : ℝ) / 2) ≤ Real.exp (-(k : ℝ) / 1) := by
      apply Real.exp_le_exp.mpr
      have := Real.pi_gt_three
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hlog4 : Real.log ((q : ℝ) * (2 + 1)) ≤ Real.log ((q : ℝ) * 4) :=
      Real.log_le_log (by positivity) (by nlinarith [hq1])
    calc _ ≤ 500 * (Real.log ((q : ℝ) * (2 + (k : ℝ))) * Real.exp (-(k : ℝ) / 1)) := by
          have := mul_le_mul hsum_c hexp_cmp (Real.exp_pos _).le (by positivity)
          linarith
      _ ≤ 500 * ((Real.log ((q : ℝ) * (2 + 1)) + 2) * Real.exp (-(k : ℝ) / (2 * 1))) :=
          mul_le_mul_of_nonneg_left hlap (by norm_num)
      _ ≤ 500 * (Real.log ((q : ℝ) * 4) + 2) * Real.exp (-(k : ℝ) / 2) := by
          rw [mul_one]
          have := mul_le_mul_of_nonneg_right (by linarith : Real.log ((q : ℝ) * (2 + 1)) + 2 ≤ Real.log ((q : ℝ) * 4) + 2)
            (Real.exp_pos (-(k : ℝ) / 2)).le
          linarith
  have hgeom : ∑ k ∈ S_idx, Real.exp (-(k : ℝ) / 2) ≤ 4 := by
    let r := Real.exp (-1 / 2)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hpow : ∀ k : ℕ, Real.exp (-(k : ℝ) / 2) = r ^ k := fun k => by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hle : ∑ k ∈ S_idx, Real.exp (-(k : ℝ) / 2) ≤ (1 - r)⁻¹ := by
      simp_rw [hpow]
      exact ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum S_idx
        (fun k _ => pow_nonneg hr0 k)).trans_eq (tsum_geometric_of_lt_one hr0 hr1)
    refine hle.trans ?_
    have hr_le : r ≤ 3 / 4 := by
      dsimp only [r]
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
      have h1 : (4 / 3 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 3) h1
      linarith [show ((4 / 3 : ℝ))⁻¹ = 3 / 4 by norm_num]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hsum_all : ∑ k ∈ S_idx, ∑ ρ ∈ Z.filter (fun ρ => bucket ρ = k),
      (analyticOrderNatAt χ.LFunction ρ : ℝ) * Real.exp (-Real.pi * (k : ℝ) / 2) ≤
      2000 * (Real.log ((q : ℝ) * 4) + 2) := by
    calc _ = ∑ k ∈ S_idx, (∑ ρ ∈ Z.filter (fun ρ => bucket ρ = k),
              (analyticOrderNatAt χ.LFunction ρ : ℝ)) * Real.exp (-Real.pi * (k : ℝ) / 2) := by
            apply Finset.sum_congr rfl; intro k _; rw [Finset.sum_mul]
      _ ≤ ∑ k ∈ S_idx, 500 * (Real.log ((q : ℝ) * 4) + 2) * Real.exp (-(k : ℝ) / 2) :=
            Finset.sum_le_sum fun k _ => hbucket_bd k
      _ = 500 * (Real.log ((q : ℝ) * 4) + 2) * ∑ k ∈ S_idx, Real.exp (-(k : ℝ) / 2) := by
            rw [← Finset.mul_sum]
      _ ≤ 500 * (Real.log ((q : ℝ) * 4) + 2) * 4 :=
            mul_le_mul_of_nonneg_left hgeom (by
              have : 0 ≤ Real.log ((q : ℝ) * 4) := Real.log_nonneg (by nlinarith [hq1])
              linarith)
      _ = 2000 * (Real.log ((q : ℝ) * 4) + 2) := by ring
  have hsq2pi : Real.sqrt (2 * Real.pi) ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
  refine hsum_le.trans ?_
  have hlog_pos : 0 ≤ Real.log ((q : ℝ) * 4) + 2 := by
    have : 0 ≤ Real.log ((q : ℝ) * 4) := Real.log_nonneg (by nlinarith [hq1])
    linarith
  have hpow_pos : 0 ≤ (2 * Real.pi * U * Real.exp t) ^ (-(1 / 2 : ℝ)) := by positivity
  calc Real.sqrt (2 * Real.pi) * (2 * Real.pi * U * Real.exp t) ^ (-(1 / 2 : ℝ)) *
        ∑ k ∈ S_idx, ∑ ρ ∈ Z.filter (fun ρ => bucket ρ = k),
          (analyticOrderNatAt χ.LFunction ρ : ℝ) * Real.exp (-Real.pi * (k : ℝ) / 2)
      ≤ 3 * (2 * Real.pi * U * Real.exp t) ^ (-(1 / 2 : ℝ)) * (2000 * (Real.log ((q : ℝ) * 4) + 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hsq2pi hpow_pos) hsum_all
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ ≤ 10 ^ 5 * (2 * Real.pi * U * Real.exp t) ^ (-(1 / 2 : ℝ)) * (Real.log ((q : ℝ) * 4) + 2) := by
        have : 0 ≤ (2 * Real.pi * U * Real.exp t) ^ (-(1 / 2 : ℝ)) * (Real.log ((q : ℝ) * 4) + 2) := by positivity
        nlinarith

/-- Pointwise bound for the upper left-edge integral `∫_0^v twistIntegrand χ (w(u(t))) (1/4 + iγ) dγ`. -/
lemma left_edge_pos_pointwise {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2)
    {N U t v : ℝ} (hN : 3 ≤ N) (hU : 0 < U) (hT : 1 ≤ N * U)
    (ht1 : -1 / 2 ≤ t) (ht2 : t ≤ 3 / 2) (hv : 0 ≤ v) :
    ‖∫ γ in (0 : ℝ)..v, twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)‖ ≤
      4 * leftGammaConst * (2 * Real.pi * U * Real.exp t) ^ (-(1 / 4 : ℝ)) *
        (Real.log ((q : ℝ) * 4) + 2) := by
  have hN0 : 0 < N := by linarith
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast q.pos_of_neZero
  have hy_le : yDamp (N * U) t ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  let B := Real.Gamma (1 / 4) / Real.Gamma (1 / 2) * Real.sqrt (2 * Real.pi)
  have hB : 0 ≤ B := by
    dsimp only [B]
    positivity [Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hM_nn : 0 ≤ leftGammaConst * (2 * Real.pi * U * Real.exp t) ^ (-(1 / 4 : ℝ)) *
      (Real.log ((q : ℝ) * 4) + 2) := by
    have hC : 0 ≤ leftGammaConst := mul_nonneg contourLogDerivBound_pos.le hB
    have hL : 0 ≤ Real.log ((q : ℝ) * 4) := Real.log_nonneg (by nlinarith [hq1])
    positivity
  have hbd : ∀ γ ∈ Set.Ioc (0 : ℝ) v,
      ‖twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)‖ ≤
        (leftGammaConst * (2 * Real.pi * U * Real.exp t) ^ (-(1 / 4 : ℝ)) *
          (Real.log ((q : ℝ) * 4) + 2)) * Real.exp (-γ / 2) := by
    intro γ hγ
    have hγ0 : 0 ≤ γ := hγ.1.le
    let s := vertical (1 / 4) γ
    have hre : s.re = 1 / 4 := by simp [s, vertical]
    have him : s.im = γ := by simp [s, vertical]
    have hlogL := primitive_logDeriv_left χ hprim s hre hGRH
    rw [him, abs_of_nonneg hγ0] at hlogL
    have hgam := gamma_quarter_decay hre
    rw [him, abs_of_nonneg hγ0] at hgam
    have hcp : ‖(wLine N (uParam N U t)) ^ (-s)‖ ≤ (2 * Real.pi * U * Real.exp t) ^ (-(1 / 4 : ℝ)) := by
      have hs_eq : s = ((1 / 4 : ℝ) : ℂ) + (γ : ℂ) * I := rfl
      rw [hs_eq, wLine_uParam_cpow_neg hN0 hU hT ht1 ht2, norm_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have hexp_le1 : Real.exp (-γ * (Real.pi / 2 - yDamp (N * U) t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hγ0, hy_le])
      have hpow_eq : (2 * Real.pi * U) ^ (-(1 / 4 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * t) =
          (2 * Real.pi * U * Real.exp t) ^ (-(1 / 4 : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (Real.exp_pos t).le, ← Real.exp_mul]
        congr 2; ring
      rw [← hpow_eq]
      exact mul_le_of_le_one_right (by positivity) hexp_le1
    have hlap := laplace_log_damp hq1 (show (1 : ℝ) ≤ 1 by norm_num) hγ0
    have hexp_cmp : Real.exp (-Real.pi * γ / 2) ≤ Real.exp (-γ / 1) := by
      apply Real.exp_le_exp.mpr
      have := Real.pi_gt_three
      nlinarith
    have hlog4 : Real.log ((q : ℝ) * (2 + 1)) ≤ Real.log ((q : ℝ) * 4) :=
      Real.log_le_log (by positivity) (by nlinarith [hq1])
    change ‖-logDeriv χ.LFunction s * (Complex.Gamma s * (wLine N (uParam N U t)) ^ (-s))‖ ≤ _
    rw [norm_mul, norm_neg, norm_mul]
    have h1 := mul_le_mul hgam hcp (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul hlogL h1 (by positivity) (mul_nonneg contourLogDerivBound_pos.le
      (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (by linarith))))
    refine h2.trans ?_
    have h3 : contourLogDerivBound * Real.log ((q : ℝ) * (2 + γ)) *
        (B * Real.exp (-Real.pi * γ / 2) * (2 * Real.pi * U * Real.exp t) ^ (-(1 / 4 : ℝ))) =
        (leftGammaConst * (2 * Real.pi * U * Real.exp t) ^ (-(1 / 4 : ℝ))) *
          (Real.log ((q : ℝ) * (2 + γ)) * Real.exp (-Real.pi * γ / 2)) := by
      dsimp only [leftGammaConst, B]; ring
    rw [h3]
    have h4 : Real.log ((q : ℝ) * (2 + γ)) * Real.exp (-Real.pi * γ / 2) ≤
        (Real.log ((q : ℝ) * 4) + 2) * Real.exp (-γ / 2) := by
      have hlog_nn : 0 ≤ Real.log ((q : ℝ) * (2 + γ)) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (by linarith))
      calc _ ≤ Real.log ((q : ℝ) * (2 + γ)) * Real.exp (-γ / 1) :=
            mul_le_mul_of_nonneg_left hexp_cmp hlog_nn
        _ ≤ (Real.log ((q : ℝ) * (2 + 1)) + 2) * Real.exp (-γ / (2 * 1)) := hlap
        _ ≤ (Real.log ((q : ℝ) * 4) + 2) * Real.exp (-γ / 2) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have hC_nn : 0 ≤ leftGammaConst * (2 * Real.pi * U * Real.exp t) ^ (-(1 / 4 : ℝ)) := by
      have hC : 0 ≤ leftGammaConst := mul_nonneg contourLogDerivBound_pos.le hB
      positivity
    exact (mul_le_mul_of_nonneg_left h4 hC_nn).trans_eq (by ring)
  have hint_exp : IntervalIntegrable (fun γ : ℝ =>
      (leftGammaConst * (2 * Real.pi * U * Real.exp t) ^ (-(1 / 4 : ℝ)) *
        (Real.log ((q : ℝ) * 4) + 2)) * Real.exp (-γ / 2)) volume 0 v := by
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.div_const 2))
  have hle := intervalIntegral.norm_integral_le_of_norm_le hv (Filter.Eventually.of_forall hbd) hint_exp
  refine hle.trans ?_
  rw [intervalIntegral.integral_const_mul]
  have hint_val : ∫ γ in (0 : ℝ)..v, Real.exp (-γ / 2) ≤ 2 := by
    have hanti : ∀ γ ∈ Set.uIcc (0 : ℝ) v, HasDerivAt (fun x => -2 * Real.exp (-x / 2)) (Real.exp (-γ / 2)) γ := by
      intro γ _
      have h1 : HasDerivAt (fun x : ℝ => -x / 2) (-1 / 2) γ := by
        simpa [neg_div] using ((hasDerivAt_id γ).neg).div_const 2
      have h2 := (h1.exp).const_mul (-2)
      refine h2.congr_deriv ?_; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
      ((Real.continuous_exp.comp (continuous_id.neg.div_const 2)).intervalIntegrable 0 v)]
    simp only [neg_zero, zero_div, Real.exp_zero]
    linarith [Real.exp_pos (-v / 2)]
  calc _ ≤ (leftGammaConst * (2 * Real.pi * U * Real.exp t) ^ (-(1 / 4 : ℝ)) *
            (Real.log ((q : ℝ) * 4) + 2)) * 2 := mul_le_mul_of_nonneg_left hint_val hM_nn
    _ ≤ 4 * leftGammaConst * (2 * Real.pi * U * Real.exp t) ^ (-(1 / 4 : ℝ)) *
          (Real.log ((q : ℝ) * 4) + 2) := by linarith

set_option maxHeartbeats 800000 in
/-- Dyadic L2 bound for the lower left-edge integral `∫_{u₀}^0 twistIntegrand χ (w(u(t))) (1/4 + iγ) dγ`. -/
lemma left_edge_neg_dyadic_l2 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2)
    {N U u₀ : ℝ} (hN : 3 ≤ N) (hU : 0 < U) (hU1 : U ≤ 1 / 2) (hT : 1 ≤ N * U) (hu₀ : u₀ ≤ 0) :
    ∫ t in (-1 / 2 : ℝ)..(3 / 2 : ℝ),
      bump t * (U * jacT (N * U) t) * Real.exp (t / 2) *
        ‖∫ γ in u₀..(0 : ℝ), twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)‖ ^ 2 ≤
      10 ^ 13 * leftGammaConst ^ 2 * (N * U) * (Real.log ((q : ℝ) * (2 + N * U)) + 2) ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast q.pos_of_neZero
  set T := N * U
  have hTpos : 0 < T := by linarith
  set R := -u₀
  have hR : 0 ≤ R := by linarith
  set LqT := Real.log ((q : ℝ) * (2 + T)) + 2
  have hLqT_ge2 : 2 ≤ LqT := by
    have : 0 ≤ Real.log ((q : ℝ) * (2 + T)) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (by linarith))
    linarith
  let h : ℝ → ℂ := fun a =>
    -logDeriv χ.LFunction (vertical (1 / 4) (-a)) * Complex.Gamma (vertical (1 / 4) (-a))
  let B := Real.Gamma (1 / 4) / Real.Gamma (1 / 2) * Real.sqrt (2 * Real.pi)
  have hB : 0 ≤ B := by
    dsimp only [B]
    positivity [Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hC_nn : 0 ≤ leftGammaConst := mul_nonneg contourLogDerivBound_pos.le hB
  have hh_bd : ∀ a : ℝ, 0 ≤ a →
      ‖h a‖ ≤ leftGammaConst * Real.log ((q : ℝ) * (2 + a)) * Real.exp (-Real.pi * a / 2) := by
    intro a ha
    let s := vertical (1 / 4) (-a)
    have hre : s.re = 1 / 4 := by simp [s, vertical]
    have him : s.im = -a := by simp [s, vertical]
    have h1 := primitive_logDeriv_left χ hprim s hre hGRH
    rw [him, abs_neg, abs_of_nonneg ha] at h1
    have h2 := gamma_quarter_decay hre
    rw [him, abs_neg, abs_of_nonneg ha] at h2
    dsimp only [h]
    rw [norm_mul, norm_neg]
    have hlog_nn : 0 ≤ Real.log ((q : ℝ) * (2 + a)) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (by linarith))
    calc ‖logDeriv χ.LFunction s‖ * ‖Complex.Gamma s‖
        ≤ (contourLogDerivBound * Real.log ((q : ℝ) * (2 + a))) * (B * Real.exp (-Real.pi * a / 2)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg contourLogDerivBound_pos.le hlog_nn)
      _ = leftGammaConst * Real.log ((q : ℝ) * (2 + a)) * Real.exp (-Real.pi * a / 2) := by
          dsimp only [leftGammaConst, B]; ring
  have hh_meas : Measurable h := by
    have hv_cont : Continuous (fun a : ℝ => vertical (1 / 4) (-a)) := by
      unfold vertical
      exact continuous_const.add ((Complex.continuous_ofReal.comp continuous_neg).mul continuous_const)
    have hL_cont : Continuous (fun a : ℝ => χ.LFunction (vertical (1 / 4) (-a))) := by
      rw [continuous_iff_continuousAt]
      intro a
      have hne1 : vertical (1 / 4) (-a) ≠ 1 := by
        intro heq
        have := congrArg Complex.re heq
        simp [vertical] at this
      exact ContinuousAt.comp (g := χ.LFunction) (f := fun a : ℝ => vertical (1 / 4) (-a))
        (DirichletCharacter.differentiableAt_LFunction χ _ (Or.inl hne1)).continuousAt hv_cont.continuousAt
    have hG_cont : Continuous (fun a : ℝ => Complex.Gamma (vertical (1 / 4) (-a))) := by
      rw [continuous_iff_continuousAt]
      intro a
      have hne : ∀ m : ℕ, vertical (1 / 4) (-a) ≠ -(m : ℂ) := by
        intro m heq
        have := congrArg Complex.re heq
        simp [vertical] at this
        linarith [Nat.cast_nonneg (α := ℝ) m]
      exact ContinuousAt.comp (g := Complex.Gamma) (f := fun a : ℝ => vertical (1 / 4) (-a))
        (Complex.differentiableAt_Gamma _ hne).continuousAt hv_cont.continuousAt
    have hld_meas : Measurable (fun a : ℝ => logDeriv χ.LFunction (vertical (1 / 4) (-a))) := by
      unfold logDeriv
      exact ((measurable_deriv χ.LFunction).comp hv_cont.measurable).div hL_cont.measurable
    exact (hld_meas.neg).mul hG_cont.measurable
  have hsub_int : ∀ t : ℝ,
      (∫ γ in u₀..(0 : ℝ), twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)) =
      ∫ a in (0 : ℝ)..R, h a * (wLine N (uParam N U t)) ^ (-(vertical (1 / 4) (-a))) := by
    intro t
    have hneg := intervalIntegral.integral_comp_neg (a := u₀) (b := 0)
      (f := fun γ => twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) (-γ)))
    simp only [neg_zero, neg_neg] at hneg
    rw [hneg]
    apply intervalIntegral.integral_congr
    intro a _
    simp [twistIntegrand, gammaKernel, h, mul_assoc]
  let K : ℝ → ℝ → ℝ → ℂ := fun t a b =>
    (h a * starRingEnd ℂ (h b) *
      ((((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (((a - b) * Real.log (2 * Real.pi * U) : ℝ) * I)) *
      ((Real.exp ((a + b) * Real.pi / 2) : ℝ) : ℂ)) *
    (((bump t * jacT T t * Real.exp (-(a + b) * yDamp T t) : ℝ) : ℂ) *
      Complex.exp (((a - b) * t : ℝ) * I))
  have hK_eq : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2 : ℝ), ∀ a b : ℝ,
      (((bump t * (U * jacT T t) * Real.exp (t / 2) : ℝ) : ℂ) *
        ((h a * (wLine N (uParam N U t)) ^ (-(vertical (1 / 4) (-a)))) *
          starRingEnd ℂ (h b * (wLine N (uParam N U t)) ^ (-(vertical (1 / 4) (-b)))))) = K t a b := by
    intro t ht a b
    have hmul := wLine_uParam_cpow_mul_conj hN0 hU hT ht.1 ht.2 (σ := 1 / 4) (a := a) (b := b)
    have hs1 : -2 * (1 / 4 : ℝ) = -(1 / 2 : ℝ) := by ring
    have hs2 : -(1 / 2 : ℝ) * t = -(t / 2) := by ring
    rw [hs1, hs2] at hmul
    have hcancel : U * Real.exp (t / 2) * ((2 * Real.pi * U) ^ (-(1 / 2 : ℝ)) * Real.exp (-(t / 2))) =
        (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ) := by
      have hexp1 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hU_eq : U * (2 * Real.pi * U) ^ (-(1 / 2 : ℝ)) = (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by positivity) hU.le]
        have hU12 : U * U ^ (-(1 / 2 : ℝ)) = U ^ (1 / 2 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one U]
          rw [← Real.rpow_add hU]; norm_num
        calc U * ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * U ^ (-(1 / 2 : ℝ)))
            = (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (U * U ^ (-(1 / 2 : ℝ))) := by ring
          _ = (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ) := by rw [hU12]
      calc _ = (U * (2 * Real.pi * U) ^ (-(1 / 2 : ℝ))) * (Real.exp (t / 2) * Real.exp (-(t / 2))) := by ring
        _ = _ := by rw [hexp1, mul_one, hU_eq]
    have hreal_eq :
        (bump t * (U * jacT T t) * Real.exp (t / 2)) *
          ((2 * Real.pi * U) ^ (-(1 / 2 : ℝ)) * Real.exp (-(t / 2)) *
            Real.exp ((a + b) * Real.pi / 2) * Real.exp (-(a + b) * yDamp T t)) =
        ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ)) * Real.exp ((a + b) * Real.pi / 2) *
          (bump t * jacT T t * Real.exp (-(a + b) * yDamp T t)) := by
      calc _ = (U * Real.exp (t / 2) * ((2 * Real.pi * U) ^ (-(1 / 2 : ℝ)) * Real.exp (-(t / 2)))) *
                Real.exp ((a + b) * Real.pi / 2) * (bump t * jacT T t * Real.exp (-(a + b) * yDamp T t)) := by ring
        _ = _ := by rw [hcancel]
    have hva : vertical (1 / 4) (-a) = ((1 / 4 : ℝ) : ℂ) + ((-a : ℝ) : ℂ) * I := rfl
    have hvb : vertical (1 / 4) (-b) = ((1 / 4 : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * I := rfl
    rw [map_mul, hva, hvb]
    calc _ = (h a * starRingEnd ℂ (h b)) *
            (((bump t * (U * jacT T t) * Real.exp (t / 2) : ℝ) : ℂ) *
              ((wLine N (uParam N U t)) ^ (-(((1 / 4 : ℝ) : ℂ) + ((-a : ℝ) : ℂ) * I)) *
                starRingEnd ℂ ((wLine N (uParam N U t)) ^ (-(((1 / 4 : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * I))))) := by ring
      _ = (h a * starRingEnd ℂ (h b)) *
            ((((bump t * (U * jacT T t) * Real.exp (t / 2)) *
              ((2 * Real.pi * U) ^ (-(1 / 2 : ℝ)) * Real.exp (-(t / 2)) *
                Real.exp ((a + b) * Real.pi / 2) * Real.exp (-(a + b) * yDamp T t)) : ℝ) : ℂ) *
            Complex.exp (((a - b) * Real.log (2 * Real.pi * U) : ℝ) * I) *
            Complex.exp (((a - b) * t : ℝ) * I)) := by
          rw [hmul]; dsimp only [T]; simp only [Complex.ofReal_mul]; ring
      _ = K t a b := by
          rw [hreal_eq]; dsimp only [K]; simp only [Complex.ofReal_mul]; ring
  have hpre_le1 : (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ) ≤ 1 := by
    have h1 : (2 * Real.pi) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by norm_num)
    have h2 : U ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hU.le (by linarith) (by norm_num)
    nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ 2 * Real.pi) (-(1 / 2 : ℝ)), Real.rpow_nonneg hU.le (1 / 2 : ℝ)]
  have hK_bd : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2 : ℝ), ∀ a ∈ Set.Ioc (0 : ℝ) R, ∀ b ∈ Set.Ioc (0 : ℝ) R,
      ‖K t a b‖ ≤ 28 * leftGammaConst ^ 2 * (Real.log ((q : ℝ) * (2 + R))) ^ 2 := by
    intro t ht a ha b hb
    have hjac : 0 ≤ jacT T t ∧ jacT T t ≤ 7 := by
      unfold jacT
      have h1 := one_sub_xScale_sq_ge hT ht.1 ht.2
      have het : Real.exp t ≤ 6 := by
        have h32 : Real.exp (3 / 2 : ℝ) ≤ 6 := by
          have := Real.exp_one_lt_d9
          have h12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have := Real.add_one_le_exp (-1 / 2 : ℝ)
            have hinv : Real.exp (1 / 2 : ℝ) = (Real.exp (-1 / 2 : ℝ))⁻¹ := by
              rw [← Real.exp_neg]; ring_nf
            rw [hinv, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
            linarith
          have h32' : Real.exp (3 / 2 : ℝ) = Real.exp 1 * Real.exp (1 / 2 : ℝ) := by
            rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (1 : ℝ), Real.exp_pos (1 / 2 : ℝ)]
        exact (Real.exp_le_exp.mpr ht.2).trans h32
      have hsq : 9 / 10 ≤ Real.sqrt (1 - (xScale T t) ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      constructor
      · positivity
      · rw [div_le_iff₀ (by linarith)]; linarith
    have hy0 : 0 ≤ yDamp T t := by
      have := yDamp_ge hT ht.1 ht.2
      have : 0 < 1 / (32 * T) := by positivity
      linarith
    have hexp_yd : Real.exp (-(a + b) * yDamp T t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [ha.1, hb.1, hy0])
    have hha := hh_bd a ha.1.le
    have hhb := hh_bd b hb.1.le
    have hlog_a : Real.log ((q : ℝ) * (2 + a)) ≤ Real.log ((q : ℝ) * (2 + R)) :=
      Real.log_le_log (by positivity [ha.1]) (by nlinarith [hq1, ha.2])
    have hlog_b : Real.log ((q : ℝ) * (2 + b)) ≤ Real.log ((q : ℝ) * (2 + R)) :=
      Real.log_le_log (by positivity [hb.1]) (by nlinarith [hq1, hb.2])
    have hlogR_nn : 0 ≤ Real.log ((q : ℝ) * (2 + R)) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (by linarith))
    change ‖(h a * starRingEnd ℂ (h b) * ((((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      Complex.exp (((a - b) * Real.log (2 * Real.pi * U) : ℝ) * I)) *
      ((Real.exp ((a + b) * Real.pi / 2) : ℝ) : ℂ)) *
      (((bump t * jacT T t * Real.exp (-(a + b) * yDamp T t) : ℝ) : ℂ) *
      Complex.exp (((a - b) * t : ℝ) * I))‖ ≤ _
    simp only [norm_mul, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _), abs_of_nonneg (Real.rpow_nonneg hU.le _),
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (bump_nonneg t), abs_of_nonneg hjac.1,
      abs_of_pos (Real.exp_pos _)]
    have hhh : ‖h a‖ * ‖h b‖ * Real.exp ((a + b) * Real.pi / 2) ≤
        leftGammaConst ^ 2 * (Real.log ((q : ℝ) * (2 + R))) ^ 2 := by
      have hm := mul_le_mul hha hhb (norm_nonneg _) (by
        exact mul_nonneg (mul_nonneg hC_nn (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (by linarith [ha.1])))) (Real.exp_pos _).le)
      have hexp1 : Real.exp (-Real.pi * a / 2) * Real.exp (-Real.pi * b / 2) * Real.exp ((a + b) * Real.pi / 2) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        have : -Real.pi * a / 2 + -Real.pi * b / 2 + (a + b) * Real.pi / 2 = 0 := by ring
        rw [this, Real.exp_zero]
      have hm2 := mul_le_mul_of_nonneg_right hm (Real.exp_pos ((a + b) * Real.pi / 2)).le
      have hlog_ab : Real.log ((q : ℝ) * (2 + a)) * Real.log ((q : ℝ) * (2 + b)) ≤ (Real.log ((q : ℝ) * (2 + R))) ^ 2 := by
        rw [sq]
        exact mul_le_mul hlog_a hlog_b
          (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (by linarith [hb.1]))) hlogR_nn
      calc ‖h a‖ * ‖h b‖ * Real.exp ((a + b) * Real.pi / 2)
          ≤ leftGammaConst * Real.log ((q : ℝ) * (2 + a)) * Real.exp (-Real.pi * a / 2) *
              (leftGammaConst * Real.log ((q : ℝ) * (2 + b)) * Real.exp (-Real.pi * b / 2)) *
              Real.exp ((a + b) * Real.pi / 2) := hm2
        _ = leftGammaConst ^ 2 * (Real.log ((q : ℝ) * (2 + a)) * Real.log ((q : ℝ) * (2 + b))) *
              (Real.exp (-Real.pi * a / 2) * Real.exp (-Real.pi * b / 2) * Real.exp ((a + b) * Real.pi / 2)) := by ring
        _ = leftGammaConst ^ 2 * (Real.log ((q : ℝ) * (2 + a)) * Real.log ((q : ℝ) * (2 + b))) := by
            rw [hexp1, mul_one]
        _ ≤ leftGammaConst ^ 2 * (Real.log ((q : ℝ) * (2 + R))) ^ 2 :=
            mul_le_mul_of_nonneg_left hlog_ab (sq_nonneg _)
    have hbj : bump t * jacT T t * Real.exp (-(a + b) * yDamp T t) ≤ 28 := by
      have h1 : bump t * jacT T t ≤ 28 := by
        have := mul_le_mul (bump_le_four t) hjac.2 hjac.1 (by norm_num)
        linarith
      have h2 := mul_le_mul h1 hexp_yd (Real.exp_pos _).le (by norm_num)
      linarith
    have hcomb : ‖h a‖ * ‖h b‖ * ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ)) *
        Real.exp ((a + b) * Real.pi / 2) * (bump t * jacT T t * Real.exp (-(a + b) * yDamp T t)) =
        (‖h a‖ * ‖h b‖ * Real.exp ((a + b) * Real.pi / 2)) *
          (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ)) * (bump t * jacT T t * Real.exp (-(a + b) * yDamp T t))) := by ring
    rw [hcomb]
    have hbj_nn : 0 ≤ bump t * jacT T t * Real.exp (-(a + b) * yDamp T t) :=
      mul_nonneg (mul_nonneg (bump_nonneg t) hjac.1) (Real.exp_pos _).le
    have hfac2 : ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ)) * (bump t * jacT T t * Real.exp (-(a + b) * yDamp T t)) ≤ 28 := by
      have := mul_le_mul hpre_le1 hbj hbj_nn zero_le_one
      linarith
    have hfac2_nn : 0 ≤ ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ)) * (bump t * jacT T t * Real.exp (-(a + b) * yDamp T t)) :=
      mul_nonneg (by positivity) hbj_nn
    have := mul_le_mul hhh hfac2 hfac2_nn (by positivity)
    linarith
  have hnonneg : 0 ≤ ∫ t in (-1 / 2 : ℝ)..(3 / 2 : ℝ),
      bump t * (U * jacT T t) * Real.exp (t / 2) *
        ‖∫ γ in u₀..(0 : ℝ), twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)‖ ^ 2 := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    have hjac_nn : 0 ≤ jacT T t := by
      unfold jacT; have := one_sub_xScale_sq_ge hT ht.1 ht.2; positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (bump_nonneg t) (mul_nonneg hU.le hjac_nn)) (Real.exp_pos _).le) (sq_nonneg _)
  have hinner_eq : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2 : ℝ),
      ((bump t * (U * jacT T t) * Real.exp (t / 2) *
          ‖∫ γ in u₀..(0 : ℝ), twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)‖ ^ 2 : ℝ) : ℂ) =
      ∫ a in Set.Ioc (0 : ℝ) R, ∫ b in Set.Ioc (0 : ℝ) R, K t a b := by
    intro t ht
    rw [hsub_int t, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      intervalIntegral.integral_of_le hR]
    rw [← integral_conj, ← integral_mul_const, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro a _
    dsimp only
    rw [← mul_assoc, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro b _
    rw [← hK_eq t ht a b]; ring
  -- Measurability & integrability of K on Ioc (-1/2) (3/2) × (Ioc 0 R × Ioc 0 R)
  set μt := volume.restrict (Set.Ioc (-1 / 2 : ℝ) (3 / 2 : ℝ))
  set μa := volume.restrict (Set.Ioc (0 : ℝ) R)
  haveI : IsFiniteMeasure μt := ⟨by simp [μt]⟩
  haveI : IsFiniteMeasure μa := ⟨by simp [μa]⟩
  have hK_meas : Measurable (fun p : ℝ × (ℝ × ℝ) => K p.1 p.2.1 p.2.2) := by
    have hx_m : Measurable (xScale T) := by
      unfold xScale
      exact measurable_const.div (measurable_const.mul Real.continuous_exp.measurable)
    have hjac_m : Measurable (jacT T) := by
      unfold jacT
      exact Real.continuous_exp.measurable.div
        (Real.continuous_sqrt.measurable.comp (measurable_const.sub (hx_m.pow_const 2)))
    have hyd_m : Measurable (yDamp T) := by
      unfold yDamp
      exact Real.measurable_arcsin.comp hx_m
    have hbump_m : Measurable bump := by
      unfold bump
      exact measurable_const.mul ((Real.continuous_sin.measurable.comp
        (measurable_const.mul (measurable_id.add measurable_const))).pow_const 4)
    have h1 : Measurable (fun p : ℝ × (ℝ × ℝ) => h p.2.1) := hh_meas.comp (measurable_fst.comp measurable_snd)
    have h2 : Measurable (fun p : ℝ × (ℝ × ℝ) => starRingEnd ℂ (h p.2.2)) :=
      Complex.continuous_conj.measurable.comp (hh_meas.comp (measurable_snd.comp measurable_snd))
    have h3 : Measurable (fun p : ℝ × (ℝ × ℝ) =>
        ((((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (((p.2.1 - p.2.2) * Real.log (2 * Real.pi * U) : ℝ) * I))) :=
      measurable_const.mul (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          (((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)).mul measurable_const)).mul measurable_const))
    have h4 : Measurable (fun p : ℝ × (ℝ × ℝ) =>
        ((Real.exp ((p.2.1 + p.2.2) * Real.pi / 2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp
        ((((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd)).mul measurable_const).div_const 2))
    have h5 : Measurable (fun p : ℝ × (ℝ × ℝ) =>
        ((bump p.1 * jacT T p.1 * Real.exp (-(p.2.1 + p.2.2) * yDamp T p.1) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (((hbump_m.comp measurable_fst).mul (hjac_m.comp measurable_fst)).mul
          (Real.continuous_exp.measurable.comp
            ((((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd)).neg).mul
              (hyd_m.comp measurable_fst))))
    have h6 : Measurable (fun p : ℝ × (ℝ × ℝ) => Complex.exp (((p.2.1 - p.2.2) * p.1 : ℝ) * I)) :=
      Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          (((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)).mul measurable_fst)).mul measurable_const)
    exact (((h1.mul h2).mul h3).mul h4).mul (h5.mul h6)
  have hK_int : Integrable (fun p : ℝ × (ℝ × ℝ) => K p.1 p.2.1 p.2.2) (μt.prod (μa.prod μa)) := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable
      (28 * leftGammaConst ^ 2 * (Real.log ((q : ℝ) * (2 + R))) ^ 2) ?_
    have hmem : ∀ᵐ p ∂(μt.prod (μa.prod μa)),
        p.1 ∈ Set.Ioc (-1 / 2 : ℝ) (3 / 2 : ℝ) ∧ p.2.1 ∈ Set.Ioc (0 : ℝ) R ∧ p.2.2 ∈ Set.Ioc (0 : ℝ) R := by
      have h1 : ∀ᵐ t ∂μt, t ∈ Set.Ioc (-1 / 2 : ℝ) (3 / 2 : ℝ) := ae_restrict_mem measurableSet_Ioc
      have h2 : ∀ᵐ a ∂μa, a ∈ Set.Ioc (0 : ℝ) R := ae_restrict_mem measurableSet_Ioc
      have h23 : ∀ᵐ ab ∂(μa.prod μa), ab.1 ∈ Set.Ioc (0 : ℝ) R ∧ ab.2 ∈ Set.Ioc (0 : ℝ) R :=
        (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
          (h2.mono fun a ha => h2.mono fun b hb => ⟨ha, hb⟩)
      exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))).mpr
        (h1.mono fun t ht => h23.mono fun ab hab => ⟨ht, hab.1, hab.2⟩)
    filter_upwards [hmem] with p ⟨ht, ha, hb⟩
    exact hK_bd p.1 ⟨ht.1.le, ht.2⟩ p.2.1 ha p.2.2 hb
  -- Swap ∫_t inside ∫_a ∫_b!
  have hswap :
      ((∫ t in (-1 / 2 : ℝ)..(3 / 2 : ℝ),
        bump t * (U * jacT T t) * Real.exp (t / 2) *
          ‖∫ γ in u₀..(0 : ℝ), twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)‖ ^ 2 : ℝ) : ℂ) =
      ∫ ab, (∫ t, K t ab.1 ab.2 ∂μt) ∂(μa.prod μa) := by
    rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 3 / 2)]
    have hstep1 : (∫ t, ((bump t * (U * jacT T t) * Real.exp (t / 2) *
          ‖∫ γ in u₀..(0 : ℝ), twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)‖ ^ 2 : ℝ) : ℂ) ∂μt) =
        ∫ t, (∫ ab, K t ab.1 ab.2 ∂(μa.prod μa)) ∂μt := by
      have hfst : ∀ᵐ t ∂μt, Integrable (fun ab : ℝ × ℝ => K t ab.1 ab.2) (μa.prod μa) :=
        hK_int.prod_right_ae
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hfst] with t ht hti
      rw [hinner_eq t ⟨ht.1.le, ht.2⟩]
      exact (MeasureTheory.integral_prod (fun ab : ℝ × ℝ => K t ab.1 ab.2) hti).symm
    exact hstep1.trans (MeasureTheory.integral_integral_swap hK_int)
  -- Bound the inner t-integral for each (a, b) via norm_osc_kernel_le!
  let g : ℝ → ℝ := fun a => leftGammaConst * Real.log ((q : ℝ) * (2 + a)) * Real.exp (-a / (64 * T))
  have hg_nn : ∀ a : ℝ, 0 ≤ a → 0 ≤ g a := fun a ha => by
    dsimp only [g]
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (show (1 : ℝ) ≤ 2 + a by linarith))
    positivity
  have hinner_bd : ∀ a ∈ Set.Ioc (0 : ℝ) R, ∀ b ∈ Set.Ioc (0 : ℝ) R,
      ‖∫ t, K t a b ∂μt‖ ≤ 10000000 * (g a * g b / (1 + (a - b) ^ 2)) := by
    intro a ha b hb
    have hconst_pull : (∫ t, K t a b ∂μt) =
        (h a * starRingEnd ℂ (h b) *
          ((((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            Complex.exp (((a - b) * Real.log (2 * Real.pi * U) : ℝ) * I)) *
          ((Real.exp ((a + b) * Real.pi / 2) : ℝ) : ℂ)) *
        ∫ t in (-1 / 2 : ℝ)..(3 / 2 : ℝ),
          (((bump t * jacT T t * Real.exp (-(a + b) * yDamp T t) : ℝ) : ℂ) *
            Complex.exp (((a - b) * t : ℝ) * I)) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 3 / 2)]
      exact integral_const_mul _ _
    rw [hconst_pull, norm_mul]
    have hosc := norm_osc_kernel_le hT ha.1.le hb.1.le
    have hpref : ‖h a * starRingEnd ℂ (h b) *
        ((((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (((a - b) * Real.log (2 * Real.pi * U) : ℝ) * I)) *
        ((Real.exp ((a + b) * Real.pi / 2) : ℝ) : ℂ)‖ ≤
        leftGammaConst ^ 2 * Real.log ((q : ℝ) * (2 + a)) * Real.log ((q : ℝ) * (2 + b)) := by
      simp only [norm_mul, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _), abs_of_nonneg (Real.rpow_nonneg hU.le _),
        abs_of_pos (Real.exp_pos _)]
      have hm := mul_le_mul (hh_bd a ha.1.le) (hh_bd b hb.1.le) (norm_nonneg _) (by
        have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (show (1 : ℝ) ≤ 2 + a by linarith [ha.1]))
        positivity)
      have hexp1 : Real.exp (-Real.pi * a / 2) * Real.exp (-Real.pi * b / 2) * Real.exp ((a + b) * Real.pi / 2) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        have : -Real.pi * a / 2 + -Real.pi * b / 2 + (a + b) * Real.pi / 2 = 0 := by ring
        rw [this, Real.exp_zero]
      have hmul_ab : ‖h a‖ * ‖h b‖ * ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ)) ≤ ‖h a‖ * ‖h b‖ * 1 :=
        mul_le_mul_of_nonneg_left hpre_le1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      calc ‖h a‖ * ‖h b‖ * ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ)) * Real.exp ((a + b) * Real.pi / 2)
          ≤ ‖h a‖ * ‖h b‖ * 1 * Real.exp ((a + b) * Real.pi / 2) :=
              mul_le_mul_of_nonneg_right hmul_ab (Real.exp_pos _).le
        _ = (‖h a‖ * ‖h b‖) * Real.exp ((a + b) * Real.pi / 2) := by ring
        _ ≤ (leftGammaConst * Real.log ((q : ℝ) * (2 + a)) * Real.exp (-Real.pi * a / 2) *
              (leftGammaConst * Real.log ((q : ℝ) * (2 + b)) * Real.exp (-Real.pi * b / 2))) *
              Real.exp ((a + b) * Real.pi / 2) := mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
        _ = leftGammaConst ^ 2 * Real.log ((q : ℝ) * (2 + a)) * Real.log ((q : ℝ) * (2 + b)) *
              (Real.exp (-Real.pi * a / 2) * Real.exp (-Real.pi * b / 2) * Real.exp ((a + b) * Real.pi / 2)) := by ring
        _ = leftGammaConst ^ 2 * Real.log ((q : ℝ) * (2 + a)) * Real.log ((q : ℝ) * (2 + b)) := by
            rw [hexp1, mul_one]
    have hlog_nn : 0 ≤ leftGammaConst ^ 2 * Real.log ((q : ℝ) * (2 + a)) * Real.log ((q : ℝ) * (2 + b)) := by
      have h1 := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (show (1 : ℝ) ≤ 2 + a by linarith [ha.1]))
      have h2 := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (show (1 : ℝ) ≤ 2 + b by linarith [hb.1]))
      positivity
    calc _ ≤ (leftGammaConst ^ 2 * Real.log ((q : ℝ) * (2 + a)) * Real.log ((q : ℝ) * (2 + b))) *
              (10000000 * Real.exp (-(a + b) / (64 * T)) / (1 + (a - b) ^ 2)) :=
            mul_le_mul hpref hosc (norm_nonneg _) hlog_nn
      _ = 10000000 * (g a * g b / (1 + (a - b) ^ 2)) := by
            dsimp only [g]
            have he : Real.exp (-(a + b) / (64 * T)) = Real.exp (-a / (64 * T)) * Real.exp (-b / (64 * T)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [he]; ring
  -- Continuous Schur test via AM-GM: g a * g b ≤ (g a ^ 2 + g b ^ 2) / 2
  have hschur_int :
      ∫ ab, g ab.1 * g ab.2 / (1 + (ab.1 - ab.2) ^ 2) ∂(μa.prod μa) ≤
      Real.pi * ∫ a in Set.Ioc (0 : ℝ) R, g a ^ 2 := by
    have hg_cont : ContinuousOn g (Set.Icc 0 R) := by
      intro a ha
      have hpos : 0 < (q : ℝ) * (2 + a) := by positivity [ha.1]
      have h1 : ContinuousAt (fun x : ℝ => Real.log ((q : ℝ) * (2 + x))) a :=
        ContinuousAt.comp (g := Real.log) (f := fun x : ℝ => (q : ℝ) * (2 + x))
          (Real.continuousAt_log hpos.ne') (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
      have h2 : ContinuousAt (fun x : ℝ => Real.exp (-x / (64 * T))) a :=
        Real.continuous_exp.continuousAt.comp (continuousAt_id.neg.div_const _)
      exact ((continuousAt_const.mul h1).mul h2).continuousWithinAt
    have hker_int : Integrable (fun ab : ℝ × ℝ => g ab.1 ^ 2 / (1 + (ab.1 - ab.2) ^ 2)) (μa.prod μa) := by
      have hm1 : ContinuousOn (fun ab : ℝ × ℝ => g ab.1 ^ 2 / (1 + (ab.1 - ab.2) ^ 2)) (Set.Icc 0 R ×ˢ Set.Icc 0 R) := by
        intro ab hab
        have h1 := (hg_cont ab.1 hab.1).pow 2
        have h1' : ContinuousWithinAt (fun p : ℝ × ℝ => g p.1 ^ 2) (Set.Icc 0 R ×ˢ Set.Icc 0 R) ab :=
          h1.comp continuous_fst.continuousWithinAt (fun p hp => hp.1)
        have h2 : ContinuousWithinAt (fun p : ℝ × ℝ => 1 + (p.1 - p.2) ^ 2) (Set.Icc 0 R ×ˢ Set.Icc 0 R) ab :=
          (continuous_const.add ((continuous_fst.sub continuous_snd).pow 2)).continuousWithinAt
        exact h1'.div h2 (by positivity)
      dsimp only [μa]
      rw [Measure.prod_restrict]
      exact (hm1.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hker_int2 : Integrable (fun ab : ℝ × ℝ => g ab.2 ^ 2 / (1 + (ab.1 - ab.2) ^ 2)) (μa.prod μa) := by
      have hswap_m := Measure.measurePreserving_swap (μ := μa) (ν := μa)
      have h := hswap_m.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hker_int
      refine h.congr (Filter.Eventually.of_forall fun ab => ?_)
      simp only [Function.comp_def, Prod.fst_swap, Prod.snd_swap]
      congr 1; ring
    have hker_ab_int : Integrable (fun ab : ℝ × ℝ => g ab.1 * g ab.2 / (1 + (ab.1 - ab.2) ^ 2)) (μa.prod μa) := by
      have hm1 : ContinuousOn (fun ab : ℝ × ℝ => g ab.1 * g ab.2 / (1 + (ab.1 - ab.2) ^ 2)) (Set.Icc 0 R ×ˢ Set.Icc 0 R) := by
        intro ab hab
        have h1 : ContinuousWithinAt (fun p : ℝ × ℝ => g p.1) (Set.Icc 0 R ×ˢ Set.Icc 0 R) ab :=
          (hg_cont ab.1 hab.1).comp continuous_fst.continuousWithinAt (fun p hp => hp.1)
        have h2 : ContinuousWithinAt (fun p : ℝ × ℝ => g p.2) (Set.Icc 0 R ×ˢ Set.Icc 0 R) ab :=
          (hg_cont ab.2 hab.2).comp continuous_snd.continuousWithinAt (fun p hp => hp.2)
        have h3 : ContinuousWithinAt (fun p : ℝ × ℝ => 1 + (p.1 - p.2) ^ 2) (Set.Icc 0 R ×ˢ Set.Icc 0 R) ab :=
          (continuous_const.add ((continuous_fst.sub continuous_snd).pow 2)).continuousWithinAt
        exact (h1.mul h2).div h3 (by positivity)
      dsimp only [μa]
      rw [Measure.prod_restrict]
      exact (hm1.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hamgm : ∫ ab, g ab.1 * g ab.2 / (1 + (ab.1 - ab.2) ^ 2) ∂(μa.prod μa) ≤
        (1 / 2 : ℝ) * (∫ ab, g ab.1 ^ 2 / (1 + (ab.1 - ab.2) ^ 2) ∂(μa.prod μa)) +
        (1 / 2 : ℝ) * (∫ ab, g ab.2 ^ 2 / (1 + (ab.1 - ab.2) ^ 2) ∂(μa.prod μa)) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hker_int.const_mul _) (hker_int2.const_mul _)]
      apply integral_mono hker_ab_int ((hker_int.const_mul _).add (hker_int2.const_mul _))
      intro ab
      have hden : 0 < 1 + (ab.1 - ab.2) ^ 2 := by positivity
      have hsq : 0 ≤ (g ab.1 - g ab.2) ^ 2 := sq_nonneg _
      have h1 : g ab.1 * g ab.2 ≤ (1 / 2) * g ab.1 ^ 2 + (1 / 2) * g ab.2 ^ 2 := by nlinarith
      have h2 := div_le_div_of_nonneg_right h1 hden.le
      dsimp only [Pi.add_apply]
      linarith [show ((1 / 2) * g ab.1 ^ 2 + (1 / 2) * g ab.2 ^ 2) / (1 + (ab.1 - ab.2) ^ 2) =
        1 / 2 * (g ab.1 ^ 2 / (1 + (ab.1 - ab.2) ^ 2)) + 1 / 2 * (g ab.2 ^ 2 / (1 + (ab.1 - ab.2) ^ 2)) by ring]
    have hsym : (∫ ab, g ab.2 ^ 2 / (1 + (ab.1 - ab.2) ^ 2) ∂(μa.prod μa)) =
        ∫ ab, g ab.1 ^ 2 / (1 + (ab.1 - ab.2) ^ 2) ∂(μa.prod μa) := by
      rw [MeasureTheory.integral_prod _ hker_int2, MeasureTheory.integral_prod_symm _ hker_int]
      apply integral_congr_ae; filter_upwards with b
      apply integral_congr_ae; filter_upwards with a
      congr 1; ring
    have hbd1 : (∫ ab, g ab.1 ^ 2 / (1 + (ab.1 - ab.2) ^ 2) ∂(μa.prod μa)) ≤
        Real.pi * ∫ a in Set.Ioc (0 : ℝ) R, g a ^ 2 := by
      rw [MeasureTheory.integral_prod _ hker_int, ← integral_const_mul]
      apply integral_mono_ae hker_int.integral_prod_left
        (((hg_cont.pow 2).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self |>.const_mul Real.pi)
      filter_upwards with a
      have hpull : (∫ b, g a ^ 2 / (1 + (a - b) ^ 2) ∂μa) = g a ^ 2 * ∫ b, (1 + (a - b) ^ 2)⁻¹ ∂μa := by
        simp_rw [div_eq_mul_inv]
        exact integral_const_mul _ _
      rw [hpull]
      have hpi : (∫ b, (1 + (a - b) ^ 2)⁻¹ ∂μa) ≤ Real.pi := by
        have hint_all : Integrable (fun b : ℝ => (1 + (a - b) ^ 2)⁻¹) volume := by
          have := integrable_inv_one_add_sq.comp_sub_left a
          exact this
        have hle := setIntegral_le_integral (s := Set.Ioc (0 : ℝ) R) hint_all (Filter.Eventually.of_forall fun b => by positivity)
        have heq : (∫ b : ℝ, (1 + (a - b) ^ 2)⁻¹) = Real.pi := by
          rw [show (fun b : ℝ => (1 + (a - b) ^ 2)⁻¹) = (fun b : ℝ => (1 + (b - a) ^ 2)⁻¹) by
            ext b; congr 2; ring]
          rw [MeasureTheory.integral_sub_right_eq_self (fun b : ℝ => (1 + b ^ 2)⁻¹) a]
          exact integral_univ_inv_one_add_sq
        exact hle.trans_eq heq
      have := mul_le_mul_of_nonneg_left hpi (sq_nonneg (g a))
      dsimp only [Pi.pow_apply]
      linarith
    linarith
  -- Bound ∫_0^R g a ^ 2 da ≤ leftGammaConst^2 * (LqT + 6)^2 * (64 * T)
  have hg2_int : (∫ a in Set.Ioc (0 : ℝ) R, g a ^ 2) ≤
      leftGammaConst ^ 2 * (LqT + 6) ^ 2 * (64 * T) := by
    have hlog64 : Real.log ((q : ℝ) * (2 + 64 * T)) ≤ Real.log ((q : ℝ) * (2 + T)) + 6 := by
      have he6 : (64 : ℝ) ≤ Real.exp 6 := by
        have h1 := Real.add_one_le_exp (1 : ℝ)
        have h6 : (2 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
        rw [← Real.exp_nat_mul] at h6; norm_num at h6; linarith
      have h2T : 2 + 64 * T ≤ (2 + T) * Real.exp 6 := by nlinarith [he6, hT]
      have h1 : (q : ℝ) * (2 + 64 * T) ≤ ((q : ℝ) * (2 + T)) * Real.exp 6 := by
        have := mul_le_mul_of_nonneg_left h2T (by linarith : 0 ≤ (q : ℝ))
        linarith
      calc Real.log ((q : ℝ) * (2 + 64 * T))
          ≤ Real.log (((q : ℝ) * (2 + T)) * Real.exp 6) := Real.log_le_log (by positivity) h1
        _ = Real.log ((q : ℝ) * (2 + T)) + 6 := by
            rw [Real.log_mul (by positivity) (Real.exp_pos 6).ne', Real.log_exp]
    have hpt : ∀ a ∈ Set.Ioc (0 : ℝ) R,
        g a ^ 2 ≤ (leftGammaConst ^ 2 * (LqT + 6) ^ 2) * Real.exp (-a / (64 * T)) := by
      intro a ha
      have hlap := laplace_log_damp hq1 (show 1 ≤ 64 * T by linarith) ha.1.le
      have hga : g a ≤ leftGammaConst * (LqT + 6) * Real.exp (-a / (128 * T)) := by
        dsimp only [g]
        calc leftGammaConst * Real.log ((q : ℝ) * (2 + a)) * Real.exp (-a / (64 * T))
            = leftGammaConst * (Real.log ((q : ℝ) * (2 + a)) * Real.exp (-a / (64 * T))) := by ring
          _ ≤ leftGammaConst * ((Real.log ((q : ℝ) * (2 + 64 * T)) + 2) * Real.exp (-a / (2 * (64 * T)))) :=
              mul_le_mul_of_nonneg_left hlap hC_nn
          _ ≤ leftGammaConst * ((LqT + 6) * Real.exp (-a / (128 * T))) := by
              rw [show (2 : ℝ) * (64 * T) = 128 * T by ring]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by dsimp only [LqT]; linarith) (Real.exp_pos _).le) hC_nn
          _ = leftGammaConst * (LqT + 6) * Real.exp (-a / (128 * T)) := by ring
      calc g a ^ 2
          ≤ (leftGammaConst * (LqT + 6) * Real.exp (-a / (128 * T))) ^ 2 := pow_le_pow_left₀ (hg_nn a ha.1.le) hga 2
        _ = leftGammaConst ^ 2 * (LqT + 6) ^ 2 * Real.exp (-a / (128 * T)) ^ 2 := by ring
        _ = leftGammaConst ^ 2 * (LqT + 6) ^ 2 * Real.exp (-a / (64 * T)) := by
            rw [show Real.exp (-a / (128 * T)) ^ 2 = Real.exp (-a / (64 * T)) by
              rw [sq, ← Real.exp_add]; congr 1; ring]
    have hg_cont : ContinuousOn (fun a => g a ^ 2) (Set.Icc 0 R) := by
      intro a ha
      have hpos : 0 < (q : ℝ) * (2 + a) := by positivity [ha.1]
      have h1 : ContinuousAt (fun x : ℝ => Real.log ((q : ℝ) * (2 + x))) a :=
        ContinuousAt.comp (g := Real.log) (f := fun x : ℝ => (q : ℝ) * (2 + x))
          (Real.continuousAt_log hpos.ne') (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
      have h2 : ContinuousAt (fun x : ℝ => Real.exp (-x / (64 * T))) a :=
        Real.continuous_exp.continuousAt.comp (continuousAt_id.neg.div_const _)
      exact (((continuousAt_const.mul h1).mul h2).pow 2).continuousWithinAt
    have hexp_int : IntegrableOn (fun a : ℝ => (leftGammaConst ^ 2 * (LqT + 6) ^ 2) * Real.exp (-a / (64 * T)))
        (Set.Ioc 0 R) volume :=
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.div_const _))).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have hle := setIntegral_mono_on (hg_cont.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self)
      hexp_int measurableSet_Ioc hpt
    refine hle.trans ?_
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hR]
    have hint_val : ∫ a in (0 : ℝ)..R, Real.exp (-a / (64 * T)) ≤ 64 * T := by
      have hanti : ∀ a ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt (fun x => -(64 * T) * Real.exp (-x / (64 * T))) (Real.exp (-a / (64 * T))) a := by
        intro a _
        have h1 : HasDerivAt (fun x : ℝ => -x / (64 * T)) (-1 / (64 * T)) a := by
          simpa [neg_div] using ((hasDerivAt_id a).neg).div_const (64 * T)
        have h2 := (h1.exp).const_mul (-(64 * T))
        refine h2.congr_deriv ?_; field_simp [hTpos.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
        ((Real.continuous_exp.comp (continuous_id.neg.div_const _)).intervalIntegrable 0 R)]
      simp only [neg_zero, zero_div, Real.exp_zero]
      have : 0 ≤ (64 * T) * Real.exp (-R / (64 * T)) := by positivity
      linarith
    exact mul_le_mul_of_nonneg_left hint_val (by positivity)
  -- Assemble everything!
  have hlhs_norm :
      ∫ t in (-1 / 2 : ℝ)..(3 / 2 : ℝ),
        bump t * (U * jacT T t) * Real.exp (t / 2) *
          ‖∫ γ in u₀..(0 : ℝ), twistIntegrand χ (wLine N (uParam N U t)) (vertical (1 / 4) γ)‖ ^ 2 =
      ‖∫ ab, (∫ t, K t ab.1 ab.2 ∂μt) ∂(μa.prod μa)‖ := by
    rw [← hswap, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  rw [hlhs_norm]
  have hdom_int : Integrable (fun ab : ℝ × ℝ => 10000000 * (g ab.1 * g ab.2 / (1 + (ab.1 - ab.2) ^ 2))) (μa.prod μa) := by
    have hg_cont : ContinuousOn g (Set.Icc 0 R) := by
      intro a ha
      have hpos : 0 < (q : ℝ) * (2 + a) := by positivity [ha.1]
      have h1 : ContinuousAt (fun x : ℝ => Real.log ((q : ℝ) * (2 + x))) a :=
        ContinuousAt.comp (g := Real.log) (f := fun x : ℝ => (q : ℝ) * (2 + x))
          (Real.continuousAt_log hpos.ne') (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
      have h2 : ContinuousAt (fun x : ℝ => Real.exp (-x / (64 * T))) a :=
        Real.continuous_exp.continuousAt.comp (continuousAt_id.neg.div_const _)
      exact ((continuousAt_const.mul h1).mul h2).continuousWithinAt
    have hm1 : ContinuousOn (fun ab : ℝ × ℝ => g ab.1 * g ab.2 / (1 + (ab.1 - ab.2) ^ 2)) (Set.Icc 0 R ×ˢ Set.Icc 0 R) := by
      intro ab hab
      have h1 : ContinuousWithinAt (fun p : ℝ × ℝ => g p.1) (Set.Icc 0 R ×ˢ Set.Icc 0 R) ab :=
        (hg_cont ab.1 hab.1).comp continuous_fst.continuousWithinAt (fun p hp => hp.1)
      have h2 : ContinuousWithinAt (fun p : ℝ × ℝ => g p.2) (Set.Icc 0 R ×ˢ Set.Icc 0 R) ab :=
        (hg_cont ab.2 hab.2).comp continuous_snd.continuousWithinAt (fun p hp => hp.2)
      have h3 : ContinuousWithinAt (fun p : ℝ × ℝ => 1 + (p.1 - p.2) ^ 2) (Set.Icc 0 R ×ˢ Set.Icc 0 R) ab :=
        (continuous_const.add ((continuous_fst.sub continuous_snd).pow 2)).continuousWithinAt
      exact (h1.mul h2).div h3 (by positivity)
    dsimp only [μa]
    rw [Measure.prod_restrict]
    exact ((hm1.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)).const_mul 10000000
  have hnorm_le : ‖∫ ab, (∫ t, K t ab.1 ab.2 ∂μt) ∂(μa.prod μa)‖ ≤
      ∫ ab, 10000000 * (g ab.1 * g ab.2 / (1 + (ab.1 - ab.2) ^ 2)) ∂(μa.prod μa) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    apply integral_mono_ae hK_int.integral_prod_right.norm hdom_int
    have h2 : ∀ᵐ a ∂μa, a ∈ Set.Ioc (0 : ℝ) R := ae_restrict_mem measurableSet_Ioc
    have h23 : ∀ᵐ ab ∂(μa.prod μa), ab.1 ∈ Set.Ioc (0 : ℝ) R ∧ ab.2 ∈ Set.Ioc (0 : ℝ) R :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
        (h2.mono fun a ha => h2.mono fun b hb => ⟨ha, hb⟩)
    filter_upwards [h23] with ab ⟨ha, hb⟩
    exact hinner_bd ab.1 ha ab.2 hb
  have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
  have hLq4 : (LqT + 6) ^ 2 ≤ 16 * LqT ^ 2 := by nlinarith [hLqT_ge2]
  calc ‖∫ ab, (∫ t, K t ab.1 ab.2 ∂μt) ∂(μa.prod μa)‖
      ≤ 10000000 * ∫ ab, g ab.1 * g ab.2 / (1 + (ab.1 - ab.2) ^ 2) ∂(μa.prod μa) := by
          rw [← integral_const_mul]; exact hnorm_le
    _ ≤ 10000000 * (Real.pi * ∫ a in Set.Ioc (0 : ℝ) R, g a ^ 2) :=
          mul_le_mul_of_nonneg_left hschur_int (by norm_num)
    _ ≤ 10000000 * (4 * (leftGammaConst ^ 2 * (LqT + 6) ^ 2 * (64 * T))) := by
          have h1 := mul_le_mul hpi4 hg2_int (setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _) (by norm_num)
          exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ ≤ 10 ^ 13 * leftGammaConst ^ 2 * T * LqT ^ 2 := by
          have h1 : leftGammaConst ^ 2 * (LqT + 6) ^ 2 * (64 * T) ≤ leftGammaConst ^ 2 * (16 * LqT ^ 2) * (64 * T) := by
            have := mul_le_mul_of_nonneg_left hLq4 (sq_nonneg leftGammaConst)
            exact mul_le_mul_of_nonneg_right this (by positivity)
          have h2 : 0 ≤ leftGammaConst ^ 2 * T * LqT ^ 2 := by positivity
          nlinarith [show 10000000 * (4 * (leftGammaConst ^ 2 * (16 * LqT ^ 2) * (64 * T))) =
            40960000000 * (leftGammaConst ^ 2 * T * LqT ^ 2) by ring]


end

end KcDeviation
