import Goldbach19.EndpointPowers

/-! # Sampling and lifting scales for the fine table grid -/

namespace Goldbach19.TablePower

open EndpointPowers

-- Weak-head reduction of the real power in the gap hypothesis needs more depth.
set_option maxRecDepth 16384

variable (p : Params) {Q S N P B : ℝ} {K : ℕ}

private theorem scale_gap_large (hgap : (2 : ℝ)^629 < Q^p.gap) : 2048 < Q^p.gap := by
  calc
    (2048 : ℝ) = 2^11 := by norm_num
    _ ≤ 2^629 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ < _ := hgap

theorem S_lower (hQ : 1 < Q) (hgap : (2 : ℝ)^629 < Q^p.gap) (hS : S = Q^p.a) :
    2048 ≤ S := by
  rw [hS]
  apply (scale_gap_large p hgap).le.trans
  apply Real.rpow_le_rpow_of_exponent_le hQ.le
  unfold Params.gap
  linarith only [p.hu, p.hw, p.scales.2.2.1]

theorem four_mul_S_sq_lt_P (hQ : 1 < Q) (hgap : (2 : ℝ)^629 < Q^p.gap)
    (hS : S = Q^p.a) (hP : Q^(1-p.u) ≤ P) : 4 * S^2 < P := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  have hs : 0 < S := by rw [hS]; positivity
  have h4 : 4 < Q^p.gap := lt_trans (by norm_num) (scale_gap_large p hgap)
  calc
    4 * S^2 < Q^p.gap * S^2 := mul_lt_mul_of_pos_right h4 (pow_pos hs 2)
    _ ≤ Q^(1-p.u) := by
      rw [hS, ← Real.rpow_mul_natCast hq.le, ← Real.rpow_add hq]
      apply Real.rpow_le_rpow_of_exponent_le hQ.le
      push_cast
      unfold Params.gap
      linarith only [p.hw, p.scales.2.2.2.1]
    _ ≤ P := hP

/-- At the closed endpoint `a = 1/3` is possible. The positive gap rules it out. -/
theorem Q_lt_S_cube (hQ : 1 < Q) (hgap : (2 : ℝ)^629 < Q^p.gap) (hS : S = Q^p.a) :
    Q < S^3 := by
  have hg : 0 < p.gap := by
    have h1 : 1 < Q^p.gap := lt_trans (by norm_num) (scale_gap_large p hgap)
    exact lt_of_not_ge fun h => h1.not_ge (Real.rpow_le_one_of_one_le_of_nonpos hQ.le h)
  calc
    Q = Q^(1 : ℝ) := (Real.rpow_one Q).symm
    _ < S^3 := by
      rw [hS, ← Real.rpow_mul_natCast (zero_lt_one.trans hQ).le]
      apply Real.rpow_lt_rpow_of_exponent_lt hQ
      push_cast
      unfold Params.gap at hg
      unfold Params.a
      linarith only [hg, p.hu, p.dlo]

theorem Q_sq_lt_S_sixth (hQ : 1 < Q) (hgap : (2 : ℝ)^629 < Q^p.gap)
    (hS : S = Q^p.a) : Q^2 < S^6 := by
  calc
    Q^2 < (S^3)^2 := pow_lt_pow_left₀ (Q_lt_S_cube p hQ hgap hS)
      (zero_lt_one.trans hQ).le (by norm_num)
    _ = S^6 := by ring

theorem S_fifth_le_Q_sq (hQ : 1 < Q) (hS : S = Q^p.a) : S^5 ≤ Q^2 := by
  rw [hS, ← Real.rpow_mul_natCast (zero_lt_one.trans hQ).le, ← Real.rpow_two]
  apply Real.rpow_le_rpow_of_exponent_le hQ.le
  push_cast
  linarith only [p.scales.2.2.2.1]

theorem B_eq_rpow (hQ : 1 < Q) (hS : S = Q^p.a) (hB : B = Q^2 / S) :
    B = Q^p.b := by
  rw [hB, hS, Params.b, Real.rpow_sub (zero_lt_one.trans hQ), Real.rpow_two]

theorem S_fourth_le_B (hQ : 1 < Q) (hS : S = Q^p.a) (hB : B = Q^2 / S) :
    S^4 ≤ B := by
  have hs : 0 < S := hS.symm ▸ Real.rpow_pos_of_pos (zero_lt_one.trans hQ) p.a
  rw [hB, le_div_iff₀ hs, ← pow_succ]
  exact S_fifth_le_Q_sq p hQ hS

theorem N_le_B (hQ : 1 < Q) (hS : S = Q^p.a) (hN : N = Q^(p.ν-p.u))
    (hB : B = Q^2 / S) : N ≤ B := by
  obtain ⟨_, _, _, _, _, _, hnb⟩ := p.sample_tests (r := 1) (by linarith only [p.hu]) le_rfl
  rw [hN, B_eq_rpow p hQ hS hB]
  exact Real.rpow_le_rpow_of_exponent_le hQ.le hnb

theorem mul_128_S_le_B (hQ : 1 < Q) (hgap : (2 : ℝ)^629 < Q^p.gap)
    (hS : S = Q^p.a) (hB : B = Q^2 / S) : 128 * S ≤ B := by
  have hl := S_lower p hQ hgap hS
  have hs : 1 ≤ S := by linarith only [hl]
  calc
    128 * S ≤ S * S := mul_le_mul_of_nonneg_right (by linarith only [hl]) (zero_le_one.trans hs)
    _ = S^2 := (sq S).symm
    _ ≤ S^4 := pow_le_pow_right₀ hs (by norm_num)
    _ ≤ B := S_fourth_le_B p hQ hS hB

theorem one_le_PS_div_Q (hQ : 1 < Q) (hS : S = Q^p.a) (hP : Q^(1-p.u) ≤ P) :
    1 ≤ P * S / Q := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  rw [one_le_div hq, hS]
  calc
    Q = Q^(1 : ℝ) := (Real.rpow_one Q).symm
    _ ≤ Q^(1-p.u+p.a) := Real.rpow_le_rpow_of_exponent_le hQ.le
      (by linarith only [p.scales.2.2.1, p.budget, p.hw])
    _ = Q^(1-p.u) * Q^p.a := Real.rpow_add hq _ _
    _ ≤ P * Q^p.a := mul_le_mul_of_nonneg_right hP (by positivity)

theorem PS_div_Q_le_S (hQ : 1 < Q) (hS : S = Q^p.a) (hPQ : P ≤ Q) :
    P * S / Q ≤ S := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  rw [div_le_iff₀ hq, mul_comm S Q, hS]
  exact mul_le_mul_of_nonneg_right hPQ (by positivity)

theorem mul_16_Q_div_P_le_B (hQ : 1 < Q) (hgap : (2 : ℝ)^629 < Q^p.gap)
    (hS : S = Q^p.a) (hP : Q^(1-p.u) ≤ P) (hB : B = Q^2 / S) : 16 * Q / P ≤ B := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  have hp : 0 < P := (Real.rpow_pos_of_pos hq _).trans_le hP
  have hr : Q / P ≤ S := by
    rw [div_le_iff₀ hp, mul_comm S P]
    exact (one_le_div hq).mp (one_le_PS_div_Q p hQ hS hP)
  calc
    16 * Q / P = 16 * (Q / P) := mul_div_assoc _ _ _
    _ ≤ 128 * S := mul_le_mul (by norm_num) hr (by positivity) (by norm_num)
    _ ≤ B := mul_128_S_le_B p hQ hgap hS hB

theorem grid_lower (hK : K = ⌈1024 * B⌉₊) : 1024 * B ≤ (K : ℝ) := by
  rw [hK]
  exact Nat.le_ceil _

theorem grid_upper (hQ : 1 < Q) (hS : S = Q^p.a) (hB : B = Q^2 / S)
    (hK : K = ⌈1024 * B⌉₊) : (K : ℝ) ≤ 2 * 1024 * B := by
  have hb : 1 ≤ B := by
    rw [B_eq_rpow p hQ hS hB]
    exact Real.one_le_rpow hQ.le (by linarith only [p.scales.2.2.2.2.1])
  rw [hK]
  linarith only [hb, Nat.ceil_lt_add_one (show 0 ≤ 1024 * B by positivity)]

theorem grid_le_Q_sq (hQ : 1 < Q) (hgap : (2 : ℝ)^629 < Q^p.gap)
    (hS : S = Q^p.a) (hB : B = Q^2 / S) (hK : K = ⌈1024 * B⌉₊) : (K : ℝ) ≤ Q^2 := by
  have hl := S_lower p hQ hgap hS
  have hs : 0 < S := by linarith only [hl]
  have hb : 0 ≤ B := by rw [hB]; positivity
  calc
    (K : ℝ) ≤ 2 * 1024 * B := grid_upper p hQ hS hB hK
    _ ≤ S * B := mul_le_mul_of_nonneg_right (by linarith only [hl]) hb
    _ = Q^2 := by rw [hB, mul_div_cancel₀ _ hs.ne']

end Goldbach19.TablePower

#print axioms Goldbach19.TablePower.four_mul_S_sq_lt_P
#print axioms Goldbach19.TablePower.Q_sq_lt_S_sixth
#print axioms Goldbach19.TablePower.N_le_B
#print axioms Goldbach19.TablePower.PS_div_Q_le_S
#print axioms Goldbach19.TablePower.mul_16_Q_div_P_le_B
#print axioms Goldbach19.TablePower.grid_lower
#print axioms Goldbach19.TablePower.grid_le_Q_sq
