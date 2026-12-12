import Goldbach19.RowPowerRank
import Goldbach19.RowPowerSharp
import Goldbach19.RowPowerRoots

/-! # Row sum at the cubic shift threshold -/

namespace Goldbach19.RowPower

open EndpointPowers

/-- Normalize the two contributions to the row sum by the edge count and
the common degree floor. The zero shift uses `T = S^3`. -/
theorem row_bound (p : Params) {Q S G Z F A D E : ℝ} (hQ : 1 < Q)
    (hS : S = Q^p.a) (hG : G = Q^(-p.g)) (hZ : 0 < Z) (hZu : Z ≤ 2^90 * Q^p.zStar)
    (hF : F = 2^22 * Z) (hA : Q^(2 + p.a) ≤ A) (hD : Q^(2*p.a - p.H) / 2^44 ≤ D)
    (hE : 0 < E)
    (hrow : E * D / 8 ≤ 2^38 * S^2 * Real.sqrt (G * Z) * E *
      (Real.sqrt (13 / S^3) + 4 * (13 * F) ^ (3/2 : ℝ) / (S * A))) :
    1 / 8 ≤ 2^129 * Q^(p.rankOne p.zStar (3*p.a)) + 2^303 * Q^p.sharp := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  have hs : 0 < S := hS.symm ▸ Real.rpow_pos_of_pos hq p.a
  have ha : 0 < A := (Real.rpow_pos_of_pos hq _).trans_le hA
  obtain ⟨hroot, hpow⟩ := roots_bound (g := p.g) hQ hZ hZu
  have hcap := add_le_add (rank_bound p hQ hS) (sharp_bound p hQ hS hA)
  rw [← mul_add, ← add_mul] at hcap
  apply le_of_mul_le_mul_right _ (show 0 < Q^(2*p.a - p.H) / 2^44 by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left hD (by norm_num : (0 : ℝ) ≤ 1 / 8)) ?_
  apply le_of_mul_le_mul_right _ hE
  rw [show 1 / 8 * D * E = E * D / 8 by ring]
  rw [hG, hF] at hrow
  refine hrow.trans ?_
  rw [mul_right_comm _ E]
  apply mul_le_mul_of_nonneg_right _ hE.le
  refine le_trans ?_ hcap
  exact mul_le_mul (mul_le_mul_of_nonneg_left hroot (by positivity))
    (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by norm_num)) (mul_pos hs ha).le))
    (by positivity) (by positivity)

end Goldbach19.RowPower

#print axioms Goldbach19.RowPower.row_bound
