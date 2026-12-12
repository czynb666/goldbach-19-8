import Mathlib

namespace Goldbach19.RowPower

theorem roots_bound {Q Z g z : ℝ} (hQ : 1 < Q) (hZ : 0 < Z) (hZ' : Z ≤ 2^90 * Q ^ z) :
    Real.sqrt (Q ^ (-g) * Z) ≤ 2^45 * Q ^ ((z - g) / 2) ∧
      (13 * (2^22 * Z)) ^ (3/2 : ℝ) ≤ 2^174 * Q ^ (3*z / 2) := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  constructor
  · refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc
      Q ^ (-g) * Z ≤ Q ^ (-g) * (2^90 * Q ^ z) :=
        mul_le_mul_of_nonneg_left hZ' (by positivity)
      _ = (2^45 * Q ^ ((z - g) / 2)) ^ 2 := by
        rw [mul_left_comm, ← Real.rpow_add hq, mul_pow, ← pow_mul,
          ← Real.rpow_mul_natCast hq.le,
          show (z - g) / 2 * ↑(2 : ℕ) = -g + z by push_cast; ring]
  · have hbase : 13 * (2^22 * Z) ≤ 2^116 * Q ^ z := by
      calc
        _ ≤ 2^4 * (2^22 * (2^90 * Q ^ z)) :=
          mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left hZ' (by positivity))
            (by positivity) (by positivity)
        _ = _ := by rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
    calc
      (13 * (2^22 * Z)) ^ (3/2 : ℝ) ≤ (2^116 * Q ^ z) ^ (3/2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      _ = 2^174 * Q ^ (3*z / 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
          show ↑(116 : ℕ) * (3/2 : ℝ) = ↑(174 : ℕ) by norm_num, Real.rpow_natCast,
          ← Real.rpow_mul hq.le, show z * (3/2) = 3*z / 2 by ring]

end Goldbach19.RowPower

#print axioms Goldbach19.RowPower.roots_bound
