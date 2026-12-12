import Mathlib

namespace Goldbach19.PrimeCut

open Finset

/-- The threshold `K = L / D` satisfies `1 < K` and `K^2 < A`. The upper bound
on `2*A*K*D^2` controls the squared width of the internal class.
These estimates use no hypotheses on the remainder. -/
theorem prime_scales {Y A D M L : ℝ} (hY : 2^48 ≤ Y) (ha : 0 < A) (had : A ≤ D)
    (hm : M < Y) (ham : A*D^4 ≤ M) (hyad : Y^(3/8 : ℝ) < A*D)
    (hdm : D^4 < M) (hl : 0 < L) (hml : M ≤ L^4) (hlm : L^4 < 16*M) :
    1 < L/D ∧ (L/D)^2 < A ∧ 2*A*(L/D)*D^2 < Y^(3/4 : ℝ) := by
  have hd : 0 < D := ha.trans_le had
  have hy : 0 < Y := lt_of_lt_of_le (by norm_num) hY
  have hL : L^4 < 16 * Y := hlm.trans (by gcongr)
  -- Compare eighth powers to absorb the factor 16 into Y^(1/8).
  have hq : 16 * Y < (A * D)^3 := by
    apply lt_of_pow_lt_pow_left₀ 8 (by positivity)
    calc
      (16 * Y)^8 = (16 : ℝ)^8 * Y^8 := mul_pow _ _ _
      _ ≤ Y * Y^8 := mul_le_mul_of_nonneg_right
        ((by norm_num : (16 : ℝ)^8 ≤ 2^48).trans hY) (by positivity)
      _ = (Y^(3/8 : ℝ))^24 := by
        rw [← Real.rpow_mul_natCast hy.le, show (3/8 : ℝ) * (24 : ℕ) = (9 : ℕ) by
          norm_num, Real.rpow_natCast]
        ring
      _ < (A * D)^24 := pow_lt_pow_left₀ hyad (by positivity) (by norm_num)
      _ = ((A * D)^3)^8 := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [one_lt_div hd]
    exact lt_of_pow_lt_pow_left₀ 4 hl.le (hdm.trans_le hml)
  · rw [div_pow, div_lt_iff₀ (by positivity)]
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    calc
      (L^2)^2 = L^4 := by ring
      _ < (A*D)^3 := hL.trans hq
      _ = A * (A^2 * D^3) := by ring
      _ ≤ D * (A^2 * D^3) := mul_le_mul_of_nonneg_right had (by positivity)
      _ = (A * D^2)^2 := by ring
  · have h256 : 256 < A * D := by
      apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
      calc
        (256 : ℝ)^3 ≤ 16 * 2^48 := by norm_num
        _ ≤ 16 * Y := by gcongr
        _ < (A * D)^3 := hq
    have h5 : (A*D)^5 ≤ Y^2 := by
      calc
        (A*D)^5 = A^3 * (A^2 * D^5) := by ring
        _ ≤ D^3 * (A^2 * D^5) := by gcongr
        _ = (A * D^4)^2 := by ring
        _ ≤ Y^2 := pow_le_pow_left₀ (by positivity) (ham.trans hm.le) _
    apply lt_of_pow_lt_pow_left₀ 4 (by positivity)
    calc
      (2*A*(L/D)*D^2)^4 = 16 * (A*D)^4 * L^4 := by
        field_simp
        ring
      _ < 16 * (A*D)^4 * (16*Y) := mul_lt_mul_of_pos_left hL (by positivity)
      _ = 256 * ((A*D)^4 * Y) := by ring
      _ ≤ A*D * ((A*D)^4 * Y) := mul_le_mul_of_nonneg_right h256.le (by positivity)
      _ = (A*D)^5 * Y := by ring
      _ ≤ Y^2 * Y := mul_le_mul_of_nonneg_right h5 hy.le
      _ = (Y^(3/4 : ℝ))^4 := by
        rw [← Real.rpow_mul_natCast hy.le, show (3/4 : ℝ) * (4 : ℕ) = (3 : ℕ) by
          norm_num, Real.rpow_natCast]
        ring

end Goldbach19.PrimeCut
