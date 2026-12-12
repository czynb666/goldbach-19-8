import Goldbach19.RichLift
import Goldbach19.RichDen
import Goldbach19.LiftGraphTable

namespace Goldbach19.Actual

open RichLift LiftGraph Finset

/-- Project a lifted weight to the first observation after cancelling a common
factor of the denominator and the opposite label. -/
theorem project_weight {S B Y θ α : ℝ} {p r : ℕ} {q k d u : ℤ}
    (hs : Scales S B Y) (hp : Label S p) (hr : Label S r)
    (ht : err (θ - r * α) ≤ 1 / (2 * 1024 * Y))
    (hk : 0 < k) (hd : 0 < d) (hq : q = k * d) (hu : (r : ℤ) = u * d) (h : ℤ) :
    (k : ℝ) + Y * err ((k : ℝ) * θ) ≤
      (3 / 2) * RichDen.W (B * p * r) α q h / d := by
  have hy := hs.ypos
  have hr' := hs.spos.trans_le hr.lower
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hq' : (q : ℝ) = k * (d : ℝ) := by exact_mod_cast hq
  have hu' : (r : ℝ) = u * (d : ℝ) := by exact_mod_cast hu
  have hq0 : 0 < (q : ℝ) := by rw [hq']; exact mul_pos (by exact_mod_cast hk) hd'
  have hA : Y * (r : ℝ) ≤ B * p * r := by
    rw [hs.grid, mul_comm S]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp.lower hs.bpos.le) hr'.le
  have he : Y * err (θ - r * α) ≤ 1 / 2 := by
    apply (mul_le_mul_of_nonneg_left ht hy.le).trans
    field_simp
    norm_num
  let n := round (θ - r * α)
  have hb : Y * ((d : ℝ) * err (k * θ)) ≤
      (q : ℝ) / 2 + |B * p * r * (q * α - h)| := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (round_le (k * θ) (k * n + u * h)) hd'.le) hy.le).trans
    rw [← abs_of_pos hd', ← abs_mul, show (d : ℝ) * (k * θ - ((k * n + u * h : ℤ) : ℝ)) =
        q * (θ - r * α - n) + r * (q * α - h) by rw [hq', hu']; push_cast; ring]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hy.le).trans
    rw [mul_add, abs_mul (q : ℝ), abs_mul (r : ℝ), abs_mul (B * (p : ℝ) * r),
      abs_of_pos hq0, abs_of_pos hr', abs_of_pos ((mul_pos hy hr').trans_le hA),
      mul_left_comm Y, ← mul_assoc Y (r : ℝ)]
    exact add_le_add ((mul_le_mul_of_nonneg_left he hq0.le).trans_eq (by ring))
      (mul_le_mul_of_nonneg_right hA (abs_nonneg _))
  rw [le_div_iff₀ hd', add_mul, ← hq', mul_assoc Y, mul_comm (err _)]
  unfold RichDen.W
  linarith only [hb, abs_nonneg (B * p * r * (q * α - h))]

#print axioms project_weight

end Goldbach19.Actual
