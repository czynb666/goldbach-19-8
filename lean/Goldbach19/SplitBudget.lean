import Goldbach19.GroupScale

/-! # Bounds for a rectangle obtained by splitting an individual factor -/

namespace Goldbach19.Collision

/-- Short enough rectangles can use the coarse height lower bound.
The sharper test only depends on the observed height and the coefficient
budget. Here `E` includes the loss in selecting a single piece. -/
theorem split_budget {x W M Z E V δ : ℝ} (hx : 1 ≤ x) (hw : 1 ≤ W) (hm : 0 < M)
    (hz : 1 ≤ Z) (ha : M ≤ W^4) (hb : M ≤ 4*x) (hc : Z*W ≤ 2^80*M)
    (hu : Z*W ≤ 4*x) (hv : x^(11/16+δ/2) ≤ 2*V)
    (ht : W ≤ 2*x^(3/8:ℝ) ∨ 2^20*(2^80)^3*E^2*M*W ≤ V^2) :
    let H := 2^80 * W
    1 ≤ H ∧ H*Z ≤ 2^82*x ∧ Z ≤ 2^82*x^(3/4:ℝ) ∧
    ((Z*H^2 ≤ 2^163*x^(11/8:ℝ) ∧ x^(11/16+δ/2) ≤ 2*V) ∨
      2*(524288*E^2*Z*H^2) ≤ V^2) := by
  dsimp only
  have hx' := zero_lt_one.trans_le hx
  have hw' := zero_lt_one.trans_le hw
  have hz' := zero_lt_one.trans_le hz
  have hh : 1 ≤ 2^80*W := hw.trans (le_mul_of_one_le_left hw'.le (by norm_num))
  have h1 : 2^80 * W * Z ≤ 2^82*x := by
    rw [mul_assoc,mul_comm W]
    exact (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 2^80)).trans_eq (by ring)
  refine ⟨hh,h1,long_bound hw' hm hx hz'.le ha hb hc,?_⟩
  rcases ht with hs|hs
  · refine Or.inl ⟨?_,hv⟩
    have h2 := mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 2^80)
    rw [sq, ← mul_assoc, mul_comm Z]
    apply (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq
    rw [show (11/8:ℝ) = 3/8+1 by norm_num,Real.rpow_add_one hx'.ne']
    ring
  · right
    calc
      _ = 2^20*(2^80)^2*E^2*W*(Z*W) := by ring
      _ ≤ 2^20*(2^80)^2*E^2*W*(2^80*M) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      _ = 2^20*(2^80)^3*E^2*M*W := by ring
      _ ≤ V^2 := hs

end Goldbach19.Collision
