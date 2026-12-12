import Goldbach19.EndpointPowers

namespace Goldbach19.RowPower

open Goldbach19.EndpointPowers

set_option exponentiation.threshold 303 in
/-- The sharp row contribution normalized by the minimum degree. -/
theorem sharp_bound (p : Params) {Q S A : ℝ} (hQ : 1 < Q) (hS : S = Q ^ p.a)
    (hA : Q ^ (2 + p.a) ≤ A) :
    2^38 * S^2 * (2^45 * Q ^ ((p.zStar - p.g) / 2)) *
        (4 * (2^174 * Q ^ (3 * p.zStar / 2)) / (S * A)) ≤
      2^303 * Q ^ p.sharp * (Q ^ (2 * p.a - p.H) / 2^44) := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  have hs : 0 < S := by rw [hS]; positivity
  have ha : 0 < A := (Real.rpow_pos_of_pos hq _).trans_le hA
  have hpow : S * Q ^ ((p.zStar - p.g) / 2) * Q ^ (3 * p.zStar / 2) =
      Q ^ p.sharp * Q ^ (2 * p.a - p.H) * Q ^ (2 + p.a) := by
    simp only [hS, ← Real.rpow_add hq]
    congr 1
    unfold Params.sharp Params.b
    ring
  rw [← mul_div_assoc, div_le_iff₀ (mul_pos hs ha)]
  calc
    _ = 2^259 * S * (S * Q ^ ((p.zStar - p.g) / 2) * Q ^ (3 * p.zStar / 2)) := by ring
    _ = 2^303 * Q ^ p.sharp * (Q ^ (2 * p.a - p.H) / 2^44) * (S * Q ^ (2 + p.a)) := by
      rw [hpow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA hs.le) (by positivity)

#print axioms sharp_bound

end Goldbach19.RowPower
