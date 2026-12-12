import Goldbach19.BilinearCount

/-! # A scale for the single-atom test

On an interval [W,2W) put H = 2W, Z = 4X/W. Choose the integer
amplification L by rounding X^(5/8)/(128 W²) down. At W = X^(1/4)
we still get 16384 (HL)² ≤ Z. The savings in the existing width
bound guarantee that at least one translate can be used. -/

namespace Goldbach19.Collision

open Finset

theorem choose_scale {x W δ : ℝ} (hx : 1 ≤ x) (hw : 0 < W)
    (ha : x^(1/4:ℝ) ≤ W) (hb : W ≤ x^(5/16-δ/4)) (hg : 128 ≤ x^(δ/2)) :
    ∃ L : ℕ, 0 < L ∧ 16384 * (2*W*L)^2 ≤ 4*x/W ∧
      (4*x/W)/(2*W*L) ≤ 512*x^(3/8:ℝ) := by
  have hp := zero_lt_one.trans_le hx
  have hc : 128 * W^2 ≤ x^(5/8:ℝ) := by
    apply (mul_le_mul hg (pow_le_pow_left₀ hw.le hb 2) (sq_nonneg _) (by positivity)).trans_eq
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    congr 1
    push_cast
    ring
  let L := ⌊x^(5/8:ℝ) / (128*W^2)⌋₊
  have hl : 0 < L := Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr hc)
  have hu : (L:ℝ)*(128*W^2) ≤ x^(5/8:ℝ) :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have ht : x^(5/8:ℝ) < ((L:ℝ)+1)*(128*W^2) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have hd : x^(5/8:ℝ) ≤ 256*L*W^2 := by
    linarith only [ht,mul_le_mul_of_nonneg_right hL (sq_nonneg W)]
  refine ⟨L,hl,?_,?_⟩
  · rw [le_div_iff₀ hw]
    apply le_of_mul_le_mul_right _ hw
    have hpow : (x^(5/8:ℝ))^2 = x*x^(1/4:ℝ) := by
      rw [← Real.rpow_mul_natCast hp.le,mul_comm x,← Real.rpow_add_one hp.ne']
      congr 1
      push_cast
      ring
    have h := pow_le_pow_left₀ (by positivity) hu 2
    rw [hpow] at h
    linarith only [h, mul_le_mul_of_nonneg_left ha hp.le]
  · rw [div_le_iff₀ (by positivity),div_le_iff₀ hw]
    have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ x^(3/8:ℝ) by positivity)
    rw [← Real.rpow_add hp, show (3/8:ℝ)+5/8 = 1 by norm_num, Real.rpow_one] at h
    linarith only [h]

theorem row_identity {X L : ℕ} {δ V W : ℝ} (hx : 0 < X) (hv : 0 < V)
    (hw : 0 < W) (hl : 0 < L) :
    let x := (X:ℝ)
    let Z := 4*x/W
    let D := 2*W*L
    let A := x^(δ/4)
    Z * D^2 * rowCost X δ V (2*W) Z L * V^2 =
      90 * (Z/D) * A * x^3 + 1296 * Z * A^2 * x^4 / V^2 := by
  dsimp only [rowCost,returnBound,partnerBound]
  have h : 0 < (X:ℝ)^(δ/4) := by positivity
  field_simp
  ring

private theorem first_power {x Z D δ : ℝ} (hx : 1 ≤ x) (hd : 0 < δ)
    (hc : Z/D ≤ 512*x^(3/8:ℝ)) :
    (Z/D) * x^(δ/4) * x^3 ≤ 512*x^(27/8+δ/2) := by
  have hp := zero_lt_one.trans_le hx
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (show 0 ≤ x^(δ/4) by positivity)) (show 0 ≤ x^3 by positivity)).trans
  rw [mul_assoc,mul_assoc,← Real.rpow_add_natCast hp.ne',← Real.rpow_add hp]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.rpow_le_rpow_of_exponent_le hx
  push_cast
  linarith

private theorem second_power {x Z V δ : ℝ} (hx : 1 ≤ x)
    (hz : Z ≤ 4*x^(3/4:ℝ)) (hv : 0 < V) (hp : x^(11/16:ℝ) ≤ 2*V) :
    Z * (x^(δ/4))^2 * x^4 / V^2 ≤ 16*x^(27/8+δ/2) := by
  have h := zero_lt_one.trans_le hx
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz
    (sq_nonneg (x^(δ/4)))) (show 0 ≤ x^4 by positivity)).trans
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 2)
    (show 0 ≤ 4*x^(27/8+δ/2) by positivity)
  apply le_trans _ (hu.trans_eq (by ring))
  rw [← Real.rpow_mul_natCast h.le,← Real.rpow_mul_natCast h.le]
  rw [mul_assoc,mul_assoc,← Real.rpow_add_natCast h.ne',← Real.rpow_add h,
    mul_assoc,← Real.rpow_add h]
  exact le_of_eq (by congr 2; push_cast; ring)

theorem row_scale {X L : ℕ} {δ V W : ℝ} (hx : 0 < X) (hv : 0 < V)
    (hw : 0 < W) (hl : 0 < L) (hd : 0 < δ)
    (ha : (X:ℝ)^(1/4:ℝ) ≤ W) (hp : (X:ℝ)^(11/16:ℝ) ≤ 2*V)
    (hc : (4*(X:ℝ)/W)/(2*W*L) ≤ 512*(X:ℝ)^(3/8:ℝ)) :
    (4*(X:ℝ)/W) * (2*W*L)^2 * rowCost X δ V (2*W) (4*(X:ℝ)/W) L * V^2 ≤
      66816 * (X:ℝ)^(27/8 + δ/2) := by
  rw [row_identity hx hv hw hl]
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have h : 0 < (X:ℝ) := by positivity
  have hz : 4*(X:ℝ)/W ≤ 4*(X:ℝ)^(3/4:ℝ) := by
    rw [div_le_iff₀ hw]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by positivity))
    rw [mul_assoc,← Real.rpow_add h,show (3/4:ℝ)+1/4 = 1 by norm_num,Real.rpow_one]
  have he := add_le_add
    (mul_le_mul_of_nonneg_left (first_power hx' hd hc) (by norm_num : (0:ℝ) ≤ 90))
    (mul_le_mul_of_nonneg_left (second_power (δ := δ) hx' hz hv hp) (by norm_num : (0:ℝ) ≤ 1296))
  exact le_trans (le_of_eq (by ring)) (he.trans_eq (by ring))

end Goldbach19.Collision
