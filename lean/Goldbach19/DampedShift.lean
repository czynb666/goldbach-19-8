import Goldbach19.DampedKernel

/-! # Uniform translated estimates at a short rational arc -/

namespace Goldbach19.Damped

open GoldbachDensity GoldbachDensityCircle ArithmeticFunction AddCircle Finset

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def amplitude (q : ℕ) : ℂ :=
  ((moebius q : ℤ) : ℂ) / (q.totient : ℂ)

noncomputable def error (X : ℝ) (i : ℕ × ℕ) (b : ℝ) (s : AddCircle (1 : ℝ)) : ℂ :=
  positiveFrequencySeries (mangoldtWeight X) (s + ((b + arcCenter i : ℝ) : AddCircle (1 : ℝ))) -
    amplitude i.1 * (geom X (s + (b : AddCircle (1 : ℝ))) - 1)

variable {X b s : ℝ} {i : ℕ × ℕ}

theorem amplitude_le {q : ℕ} (hq : 0 < q) : ‖amplitude q‖ ≤ 1 := by
  rw [amplitude, norm_div, Complex.norm_natCast]
  have hφ : 1 ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  exact (div_le_one (by linarith)).mpr ((norm_moebius_le _).trans hφ)

private theorem crude (hX : 1 ≤ X) (t : AddCircle (1 : ℝ)) :
    ‖positiveFrequencySeries (mangoldtWeight X) t‖ ≤ 300 * X * X ^ (1/144 : ℝ) := by
  let r := rate X
  let V := X ^ (1/144 : ℝ)
  have hx : 0 < X := by linarith
  have hr : 0 < r := rate_pos X
  have hr' : r < 1 := rate_lt hx
  have hV : 1 ≤ V := Real.one_le_rpow hX (by norm_num)
  have hlog : Real.log X ≤ 144 * V := by
    have h := Real.log_le_rpow_div hx.le (by norm_num : (0:ℝ)<1/144)
    change Real.log X ≤ V / (1/144) at h
    linarith
  have hseq : HasSum (fun n : ℕ => Real.log X * r ^ n + (n : ℝ) * r ^ n / X)
      (Real.log X * (1-r)⁻¹ + r / (1-r)^2 / X) :=
    ((hasSum_geometric_of_lt_one hr.le hr').mul_left _).add
      ((hasSum_coe_mul_geometric_of_norm_lt_one
        (show ‖r‖ < 1 by rwa [Real.norm_eq_abs,abs_of_pos hr])).div_const X)
  have hh (n : ℕ) : ‖mangoldtWeight X n‖ ≤ Real.log X * r ^ n + (n : ℝ) * r ^ n / X := by
    have hΛ : vonMangoldt n ≤ Real.log X + (n : ℝ)/X := by
      by_cases hn : n = 0
      · rw [hn,ArithmeticFunction.map_zero]
        exact add_nonneg (Real.log_nonneg hX) (by positivity)
      have hnp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hl := Real.log_le_sub_one_of_pos (div_pos hnp hx)
      rw [Real.log_div hnp.ne' hx.ne'] at hl
      linarith only [hl, vonMangoldt_le_log (n := n)]
    rw [mangoldtWeight, Complex.norm_real, Real.norm_eq_abs, ← rate_pow,
      abs_of_nonneg (mul_nonneg vonMangoldt_nonneg (pow_nonneg hr.le _))]
    apply (mul_le_mul_of_nonneg_right hΛ (pow_nonneg hr.le _)).trans_eq
    unfold r
    ring
  have hs : Summable fun n => ‖mangoldtWeight X n * fourier (n : ℤ) t‖ := by
    simpa using mangoldtWeight_summable hX
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  simp only [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  apply ((mangoldtWeight_summable hX).tsum_le_tsum hh hseq.summable).trans
  rw [hseq.tsum_eq]
  have hinv : (1-r)⁻¹ ≤ 2 * X :=
    by rw [← one_div]; exact (div_le_iff₀ (sub_pos.mpr hr')).mpr (rate_gap hX)
  have h2 : r / (1-r)^2 / X ≤ 4 * X := by
    rw [div_eq_mul_inv r, ← inv_pow]
    apply (div_le_iff₀ hx).mpr
    apply (mul_le_of_le_one_left (sq_nonneg _) hr'.le).trans
    apply (pow_le_pow_left₀ (by positivity) hinv 2).trans_eq
    ring
  have h1 := mul_le_mul hlog hinv (by positivity) (by positivity)
  change _ ≤ 300 * X * V
  linarith only [h1, h2, hx, mul_le_mul_of_nonneg_left hV hx.le]

private theorem small_scale (hX : 4096 ≤ X) (hi : 0 < i.1)
    (hq : (i.1 : ℝ) ≤ X ^ (1/3 : ℝ)) (hb : (i.1 : ℝ)*|b| ≤ X ^ (-2/3 : ℝ))
    (hs : |s| ≤ 1/64) :
    ‖phase X (s+b)‖ ≤ 1/2 ∧
    Real.sqrt ((i.1 : ℝ) * (X * ‖phase X (s+b)‖)) * Real.sqrt X ≤
      4 * X ^ (2/3 : ℝ) * Real.sqrt (1 + X * |s|) := by
  have hx : 0 < X := by linarith
  have hi' : 1 ≤ (i.1 : ℝ) := by exact_mod_cast hi
  have hb' : |b| ≤ 1/64 := by
    apply (le_mul_of_one_le_left (abs_nonneg b) hi').trans
    apply hb.trans
    have h : (4096 : ℝ) ^ (-2/3 : ℝ) ≤ 1 / 64 := by
      rw [show (4096 : ℝ) = 16 ^ 3 by norm_num,
        ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 16)]
      norm_num
    exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hX (by norm_num)).trans h
  have hn := phase_bound hx (s+b)
  constructor
  · have hinv : X⁻¹ ≤ 1 / 4096 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hX
    linarith only [hn, hinv, hs, hb', abs_add_le s b]
  have hxq : X * X ^ (-2/3 : ℝ) = X ^ (1/3 : ℝ) := by
    calc
      _ = X ^ (1 : ℝ) * X ^ (-2/3 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx]; norm_num
  have ht : (i.1 : ℝ) * (X * ‖phase X (s+b)‖) ≤
      16 * X ^ (1/3 : ℝ) * (1 + X * |s|) := by
    have h1 := mul_le_mul_of_nonneg_left hn (show 0 ≤ (i.1 : ℝ) * X by positivity)
    have h2 := mul_le_mul_of_nonneg_left (abs_add_le s b)
      (show 0 ≤ (i.1 : ℝ) * X by positivity)
    have h3 := (mul_le_mul_of_nonneg_left hb hx.le).trans_eq hxq
    have h4 := mul_le_mul_of_nonneg_right hq (show 0 ≤ X * |s| by positivity)
    have h5 : (i.1 : ℝ) * X * X⁻¹ = i.1 := by field_simp
    nlinarith only [h1,h2,h3,h4,h5,hq,
      (by positivity : 0 ≤ X ^ (1/3 : ℝ) * (X * |s|))]
  apply (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht) (Real.sqrt_nonneg X)).trans_eq
  rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ 16 * X ^ (1/3 : ℝ)),
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16)]
  have hf : Real.sqrt (X ^ (1/3 : ℝ)) * Real.sqrt X = X ^ (2/3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    norm_num
  rw [← hf, show Real.sqrt 16 = 4 by norm_num]
  ring

theorem shifted (hg : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (i : ℕ × ℕ) (b s : ℝ), 4096 ≤ X → 0 < i.1 →
      i.2.Coprime i.1 → (i.1 : ℝ) ≤ X ^ (1/3 : ℝ) → (i.1 : ℝ) * |b| ≤ X ^ (-2/3 : ℝ) →
      ‖error X i b (s : AddCircle (1 : ℝ))‖ ≤
        C * X ^ (2/3 : ℝ) * X ^ (1/144 : ℝ) * Real.sqrt (1 + X * |s|) := by
  obtain ⟨C,hC,h⟩ := exponential_arc hg
  refine ⟨4*C + 2500, by positivity, ?_⟩
  intro X i b s hX hi ha hq hb
  let V := X ^ (1/144 : ℝ)
  let U := X ^ (2/3 : ℝ)
  let W := Real.sqrt (1 + X * |s|)
  have hx : 0 < X := by linarith
  have hx' : 1 ≤ X := by linarith
  have hV : 1 ≤ V := Real.one_le_rpow hx' (by norm_num)
  have hU : 1 ≤ U := Real.one_le_rpow hx' (by norm_num)
  have hW : 1 ≤ W := Real.one_le_sqrt.mpr (by simp [mul_nonneg hx.le (abs_nonneg s)])
  have hp : 1 ≤ U * V * W := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hU hV) hW
  change _ ≤ (4*C + 2500) * U * V * W
  rw [error, ← AddCircle.coe_add, ← AddCircle.coe_add, ← add_assoc]
  by_cases hs : |s| ≤ 1/64
  · obtain ⟨hn,hs'⟩ := small_scale hX hi hq hb hs
    have hq' : (i.1 : ℝ) ≤ X := hq.trans ((Real.rpow_le_rpow_of_exponent_le hx'
      (by norm_num : (1:ℝ)/3 ≤ 1)).trans_eq (Real.rpow_one X))
    have hz : 0 < ‖phase X (s+b)‖ := by
      apply lt_of_lt_of_le _ (Complex.re_le_norm _)
      rw [phase_re]
      positivity
    have h1 := h X i.1 i.2 (s+b) hx' hi ha hq' (by linarith)
    have h2 : ‖majorProfile X i.1 (s+b) -
        amplitude i.1 * (geom X ((s+b : ℝ) : AddCircle (1 : ℝ)) - 1)‖ ≤ 2 := by
      rw [norm_sub_rev, geom_phase hx]
      change ‖amplitude i.1 * _ - amplitude i.1 / phase X (s+b)‖ ≤ _
      rw [div_eq_mul_inv, ← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (amplitude_le hi)).trans (pole_error hz hn)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (majorProfile X i.1 (s+b)) _).trans
    apply (add_le_add h1 h2).trans
    change _ ≤ 4 * U * W at hs'
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs' hC.le)
      (show 0 ≤ V by linarith)
    dsimp only [V] at h3 hp ⊢
    linarith only [h3,hp]
  have hnorm : ‖geom X ((s+b : ℝ) : AddCircle (1 : ℝ)) - 1‖ ≤ 2 * X + 1 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    exact add_le_add (geom_size hx' _) le_rfl
  have hs' : Real.sqrt X ≤ 8 * W := by
    have ht : X ≤ 64 * (1 + X * |s|) := by
      linarith only [mul_le_mul_of_nonneg_left (not_le.mp hs).le hx.le]
    apply (Real.sqrt_le_sqrt ht).trans_eq
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 64), show Real.sqrt 64 = 8 by norm_num]
  have hX' : X ≤ U * Real.sqrt X := by
    unfold U
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
    exact (Real.rpow_one X).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hx' (by norm_num))
  have ht : X * V ≤ U * (8 * W) * V :=
    mul_le_mul_of_nonneg_right (hX'.trans (mul_le_mul_of_nonneg_left hs' (by linarith))) (by linarith)
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  apply (add_le_add (crude hx' _) ((mul_le_of_le_one_left (norm_nonneg _) (amplitude_le hi)).trans hnorm)).trans
  have hpos := mul_nonneg hC.le (show 0 ≤ U * V * W by linarith)
  have hXV := mul_le_mul_of_nonneg_left hV hx.le
  dsimp only [V] at ht hp hpos hXV ⊢
  linarith only [ht,hpos,hXV,hx',hp]

end Goldbach19.Damped
