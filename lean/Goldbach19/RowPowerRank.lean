import Goldbach19.EndpointPowers

namespace Goldbach19.RowPower

open Goldbach19.EndpointPowers

/-- Rank-one row contribution at `t = 3 * p.a`, normalized by the degree floor. -/
theorem rank_bound (p : Params) {Q S : ℝ} (hQ : 1 < Q) (hS : S = Q ^ p.a) :
    2^38 * S^2 * (2^45 * Q ^ ((p.zStar - p.g) / 2)) * Real.sqrt (13 / S^3) ≤
      2^129 * Q ^ (p.rankOne p.zStar (3 * p.a)) * (Q ^ (2 * p.a - p.H) / 2^44) := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  have hs : 0 < S := hS.symm ▸ Real.rpow_pos_of_pos hq p.a
  have hsq : (Q ^ (3 * p.a / 2))^2 = S^3 := by
    rw [hS, ← Real.rpow_mul_natCast hq.le, ← Real.rpow_mul_natCast hq.le]
    congr 1
    push_cast
    ring
  have hroot : Real.sqrt (13 / S^3) ≤ 4 / Q ^ (3 * p.a / 2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, hsq]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hpow : S^2 * Q ^ ((p.zStar - p.g) / 2) / Q ^ (3 * p.a / 2) =
      Q ^ (p.rankOne p.zStar (3 * p.a)) * Q ^ (2 * p.a - p.H) := by
    rw [hS, ← Real.rpow_mul_natCast hq.le, ← Real.rpow_add hq, ← Real.rpow_sub hq,
      ← Real.rpow_add hq]
    congr 1
    unfold Params.rankOne
    push_cast
    ring
  calc
    _ ≤ 2^38 * S^2 * (2^45 * Q ^ ((p.zStar - p.g) / 2)) * (4 / Q ^ (3 * p.a / 2)) :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = 2^85 * (S^2 * Q ^ ((p.zStar - p.g) / 2) / Q ^ (3 * p.a / 2)) := by ring
    _ = _ := by rw [hpow]; ring

end Goldbach19.RowPower

#print axioms Goldbach19.RowPower.rank_bound
