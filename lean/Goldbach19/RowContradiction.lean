import Goldbach19.RowPower

/-! # Contradiction at the actual cubic shift threshold -/

namespace Goldbach19.EndpointPowers

set_option maxRecDepth 16384

/-- The threshold is `S³`, whose exponent may be smaller than `6/5`.
The corresponding loss is paid by the stronger estimates with `w`. -/
theorem Params.cubic_rank (p : Params) :
    p.rankOne p.zStar (3*p.a) ≤ -1/20 - 2*p.w := by
  unfold Params.rankOne Params.a Params.g
  linarith only [p.H_bounds.1,p.H_bounds.2,p.z_bounds.2.1,p.dlo]

theorem Params.row_small (p : Params) {Q : ℝ} (hQ : 1 < Q)
    (hgap : (2:ℝ)^629 < Q^p.gap) :
    2^129 * Q^(p.rankOne p.zStar (3*p.a)) + 2^303 * Q^p.sharp < 1/8 := by
  have hq := zero_lt_one.trans hQ
  have h1 : p.rankOne p.zStar (3*p.a) + p.gap ≤ 0 := by
    unfold Params.gap
    linarith only [p.cubic_rank,p.hu,p.hw]
  have h2 : p.sharp + p.gap ≤ 0 := by
    have h := p.sharp_bound.2
    unfold Params.gap at h ⊢
    linarith only [p.budget,h]
  have hr {e : ℝ} (he : e + p.gap ≤ 0) : Q^e * Q^p.gap ≤ 1 := by
    rw [← Real.rpow_add hq]
    exact Real.rpow_le_one_of_one_le_of_nonpos hQ.le he
  apply lt_of_mul_lt_mul_right _ (Real.rpow_pos_of_pos hq p.gap).le
  rw [add_mul,mul_assoc,mul_assoc (2^303:ℝ)]
  apply lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left (hr h1) (by positivity))
    (mul_le_mul_of_nonneg_left (hr h2) (by positivity)))
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left hgap (by norm_num : (0:ℝ) < 1/8))
  rw [mul_one,mul_one]
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 129 ≤ 303 by decide)
  calc
    _ ≤ (2:ℝ)^303 + 2^303 := add_le_add h le_rfl
    _ = (1/8:ℝ)*2^307 := by
      rw [show (2:ℝ)^307 = 2^303*2^4 from pow_add _ 303 4,← two_mul,mul_left_comm]
      norm_num [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by decide)) (by norm_num)

end Goldbach19.EndpointPowers
