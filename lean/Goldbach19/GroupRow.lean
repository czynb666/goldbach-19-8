import Goldbach19.BilinearCount

/-! # The row estimate for a group of factors

The product HZ may vary. Retaining HZ + X in the identity separates the
two terms that use the bounds for Z/(HL) and Z, respectively.
-/

namespace Goldbach19.Collision

private theorem group_row_identity {X L : ℕ} {δ V H Z : ℝ} (hx : 0 < X) (hv : 0 < V)
    (hh : 0 < H) (hl : 0 < L) :
    let x := (X:ℝ)
    let D := H*L
    let A := x^(δ/4)
    let B := H*Z+x
    Z * D^2 * rowCost X δ V H Z L * V^2 =
      5/4 * (H*Z) * B * (Z/D) * A * x + 16 * B^2 * Z * A^2 * x^2 / V^2 := by
  dsimp only [rowCost, returnBound, partnerBound]
  have h : 0 < (X:ℝ)^(δ/4) := by positivity
  field_simp
  ring

private theorem group_first_power {x Z D δ : ℝ} (hx : 1 ≤ x) (hd : 0 < δ)
    (hc : Z/D ≤ 2^49*x^(3/8:ℝ)) :
    (Z/D) * x^(δ/4) * x^3 ≤ 2^49*x^(27/8+δ/2) := by
  have hp := zero_lt_one.trans_le hx
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (show 0 ≤ x^(δ/4) by positivity)) (show 0 ≤ x^3 by positivity)).trans
  rw [mul_assoc, mul_assoc, ← Real.rpow_add_natCast hp.ne', ← Real.rpow_add hp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hx
  push_cast
  linarith

private theorem group_second_power {x Z V δ : ℝ} (hx : 1 ≤ x)
    (hz : Z ≤ 2^82*x^(3/4:ℝ)) (hv : 0 < V) (hp : x^(11/16:ℝ) ≤ 2*V) :
    Z * (x^(δ/4))^2 * x^4 / V^2 ≤ 2^84*x^(27/8+δ/2) := by
  have h := zero_lt_one.trans_le hx
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz
    (sq_nonneg (x^(δ/4)))) (show 0 ≤ x^4 by positivity)).trans
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 2)
    (show 0 ≤ 2^82*x^(27/8+δ/2) by positivity)
  apply le_trans _ (hu.trans_eq (by ring))
  rw [← Real.rpow_mul_natCast h.le, ← Real.rpow_mul_natCast h.le]
  rw [mul_assoc, mul_assoc, ← Real.rpow_add_natCast h.ne', ← Real.rpow_add h,
    mul_assoc, ← Real.rpow_add h]
  exact le_of_eq (by congr 2; push_cast; ring)

theorem group_row {X L : ℕ} {δ V H Z : ℝ} (hx : 0 < X) (hv : 0 < V)
    (hh : 0 < H) (hz : 0 < Z) (hl : 0 < L) (hd : 0 < δ)
    (ha : H*Z ≤ 2^82*(X:ℝ)) (hb : Z ≤ 2^82*(X:ℝ)^(3/4:ℝ))
    (hp : (X:ℝ)^(11/16:ℝ) ≤ 2*V)
    (hc : Z/(H*L) ≤ 2^49*(X:ℝ)^(3/8:ℝ)) :
    Z * (H*L)^2 * rowCost X δ V H Z L * V^2 ≤
      2^270 * (X:ℝ)^(27/8 + δ/2) := by
  rw [group_row_identity hx hv hh hl]
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hB : H*Z+(X:ℝ) ≤ 2^83*(X:ℝ) := by linarith only [ha, hx']
  let x := (X:ℝ)
  let A := x^(δ/4)
  let T := x^(27/8+δ/2)
  calc
    _ ≤ 5/4 * (2^82*x) * (2^83*x) * (Z/(H*L)) * A * x +
        16 * (2^83*x)^2 * Z * A^2 * x^2 / V^2 := by gcongr
    _ = (5/4 * 2^82 * 2^83) * (Z/(H*L) * A * x^3) +
        (16 * (2^83)^2) * (Z * A^2 * x^4 / V^2) := by ring
    _ ≤ (5/4 * 2^82 * 2^83) * (2^49*T) + (16 * (2^83)^2) * (2^84*T) :=
      add_le_add (mul_le_mul_of_nonneg_left (group_first_power hx' hd hc) (by positivity))
        (mul_le_mul_of_nonneg_left (group_second_power hx' hb hv hp) (by positivity))
    _ ≤ 2^270*T := by
      rw [← mul_assoc, ← mul_assoc (16 * (2^83)^2 : ℝ), ← add_mul]
      apply mul_le_mul_of_nonneg_right _ (by unfold T x; positivity)
      rw [show 270 = 135+135 from rfl, pow_add]
      norm_num


end Goldbach19.Collision
