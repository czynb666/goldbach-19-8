import Goldbach19.EndpointPowers

/-! # Denominator counts and the two deletion costs per vertex -/

namespace Goldbach19.TablePower

open EndpointPowers

variable (p : Params)

/-- Rank-one and area terms for the unreduced denominator count. -/
theorem denominator_count_le {Q P F A : ℝ} (hQ : 1 < Q) (hP : Q^(1-p.u) ≤ P)
    (hF : 0 < F) (hFmax : F ≤ 2^112 * Q^p.zStar) (hA : Q^(2+p.a) ≤ A) :
    3 * F / P + 2 * F^2 / A ≤ 2^227 * Q^(3/5 : ℝ) := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  obtain ⟨ha, hr⟩ := max_le_iff.mp (p.denominator_bounds (r := 1-p.u) le_rfl).2.2.2
  rw [show p.A = 2 + p.a by unfold Params.A Params.b; ring] at ha
  have h₁ : F / P ≤ 2^112 * Q^(3/5 : ℝ) := by
    calc
      F / P ≤ 2^112 * Q^p.zStar / Q^(1-p.u) := div_le_div₀ (by positivity) hFmax
        (Real.rpow_pos_of_pos hq _) hP
      _ = 2^112 * Q^(p.zStar - (1-p.u)) := by rw [mul_div_assoc, ← Real.rpow_sub hq]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ.le hr)
        (by positivity)
  have h₂ : F^2 / A ≤ (2^112)^2 * Q^(3/5 : ℝ) := by
    calc
      F^2 / A ≤ (2^112 * Q^p.zStar)^2 / Q^(2+p.a) := div_le_div₀ (sq_nonneg _)
        (pow_le_pow_left₀ hF.le hFmax 2) (Real.rpow_pos_of_pos hq _) hA
      _ = (2^112)^2 * Q^(2*p.zStar - (2+p.a)) := by
        rw [mul_pow, mul_div_assoc, Real.rpow_sub hq, two_mul p.zStar,
          Real.rpow_add hq p.zStar p.zStar, sq (Q^p.zStar)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ.le ha)
        (by positivity)
  calc
    _ = 3 * (F / P) + 2 * (F^2 / A) := by rw [mul_div_assoc, mul_div_assoc]
    _ ≤ 3 * (2^112 * Q^(3/5 : ℝ)) + 2 * ((2^112)^2 * Q^(3/5 : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
        (mul_le_mul_of_nonneg_left h₂ (by norm_num))
    _ = (3 * 2^112 + 2 * (2^112)^2) * Q^(3/5 : ℝ) := by rw [add_mul, mul_assoc, mul_assoc 2]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

set_option maxRecDepth 8192

private theorem deletion_cost_lt {Q D c x : ℝ} (hQ : 1 < Q) (hgap : 2^629 < Q^p.gap)
    (hD : Q^(2*p.a-p.H) / 2^44 ≤ D) (hc : c * 16 * (2^44)^2 ≤ (2^175)^2)
    (hx : p.gap + x ≤ 2 * (2*p.a-p.H)) : c * Q^x < D^2 / 16 := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  have hbudget : (2^175 : ℝ)^2 < Q^p.gap := by
    apply lt_of_le_of_lt _ hgap
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hsq := pow_le_pow_left₀ (by positivity) hD 2
  refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right hsq (by norm_num : (0:ℝ) ≤ 16))
  rw [div_pow, lt_div_iff₀ (by norm_num : (0:ℝ) < 16),
    lt_div_iff₀ (by positivity : (0:ℝ) < (2^44)^2)]
  calc
    c * Q^x * 16 * (2^44)^2 = c * 16 * (2^44)^2 * Q^x := by ac_rfl
    _ < Q^p.gap * Q^x := mul_lt_mul_of_pos_right (hc.trans_lt hbudget) (Real.rpow_pos_of_pos hq _)
    _ ≤ (Q^(2*p.a-p.H))^2 := by
      rw [← Real.rpow_add hq, sq, ← Real.rpow_add hq, ← two_mul]
      exact Real.rpow_le_rpow_of_exponent_le hQ.le hx

/-- Loss in both orientations from a nonprimitive numerator. -/
theorem nonreduced_loss_lt {Q S D G : ℝ} (hQ : 1 < Q) (hgap : 2^629 < Q^p.gap)
    (hS : S = Q^p.a) (hD : Q^(2*p.a-p.H) / 2^44 ≤ D) (hG : G = Q^(-p.g)) :
    2 * 147 * 2^22 * G * S^3 * (2^227 * Q^(3/5 : ℝ)) < D^2 / 16 := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  calc
    _ = (2 * 147 * 2^22 * 2^227) * Q^(-p.g + p.a * ↑(3:ℕ) + 3/5) := by
      rw [hS, hG, Real.rpow_add hq, Real.rpow_add hq, Real.rpow_mul_natCast hq.le]
      ac_rfl
    _ < _ := by
      apply deletion_cost_lt p hQ hgap hD
      · norm_num
      · unfold Params.gap
        push_cast
        linarith only [p.deletion_bounds.2.1, p.hu, p.hw]

/-- With cutoff `S^3`, only one small reduced denominator contributes per vertex. -/
theorem small_shift_loss_lt {Q S D G : ℝ} (hQ : 1 < Q) (hgap : 2^629 < Q^p.gap)
    (hS : S = Q^p.a) (hD : Q^(2*p.a-p.H) / 2^44 ≤ D) (hG : G = Q^(-p.g)) :
    2 * 49 * 2^22 * G * S^4 < D^2 / 16 := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  calc
    _ = 2 * 49 * 2^22 * Q^(-p.g + p.a * ↑(4:ℕ)) := by
      rw [hS, hG, Real.rpow_add hq, Real.rpow_mul_natCast hq.le]
      ac_rfl
    _ < _ := by
      apply deletion_cost_lt p hQ hgap hD
      · norm_num
      · unfold Params.gap
        push_cast
        linarith only [p.deletion_bounds.2.2, p.dhi, p.hu, p.hw]

#print axioms denominator_count_le
#print axioms nonreduced_loss_lt
#print axioms small_shift_loss_lt

end Goldbach19.TablePower
