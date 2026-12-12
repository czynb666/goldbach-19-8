import Mathlib

namespace Goldbach19.Collision

open Finset

/-- The same amplification length works in the sparse and dense cases. -/
theorem group_scale {H Z x : ℝ} (hh : 0 < H) (hz : 1 ≤ Z) (hx : 1 ≤ x)
    (ha : Z ≤ 2^82 * x^(3/4:ℝ)) :
    ∃ L : ℕ, 0 < L ∧ (16384 * (H*L)^2 ≤ Z ∨ L = 1) ∧
      Z / (H*L) ≤ 2^49*x^(3/8:ℝ) := by
  have hz0 : 0 ≤ Z := zero_le_one.trans hz
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hp : 0 < 128 * H := by positivity
  let r := Real.sqrt Z / (128 * H)
  let L := max 1 ⌊r⌋₊
  have hL : 1 ≤ L := le_max_left _ _
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨L, hL, ?_, ?_⟩
  · rcases le_total 1 ⌊r⌋₊ with h | h
    · left
      have hle : (L : ℝ) ≤ r := by
        unfold L
        rw [max_eq_right h]
        exact Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) hp.le)
      calc
        16384 * (H*L)^2 = ((L : ℝ) * (128 * H))^2 := by ring
        _ ≤ (Real.sqrt Z)^2 := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hp).mp hle) 2
        _ = Z := Real.sq_sqrt hz0
    · exact Or.inr (max_eq_left h)
  · have hf : (⌊r⌋₊ : ℝ) ≤ L := by exact_mod_cast (le_max_right 1 ⌊r⌋₊)
    have hr : r ≤ (L : ℝ) + L :=
      (Nat.lt_floor_add_one r).le.trans (add_le_add hf hL')
    have hs : Real.sqrt Z ≤ 2^41 * x^(3/8:ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, ← Real.rpow_mul_natCast hx0,
        show (3/8:ℝ) * ↑(2:ℕ) = 3/4 by norm_num, ← pow_mul]
      exact ha
    apply (div_le_iff₀ (mul_pos hh (zero_lt_one.trans_le hL'))).mpr
    calc
      Z = Real.sqrt Z * Real.sqrt Z := (Real.mul_self_sqrt hz0).symm
      _ ≤ (2^41 * x^(3/8:ℝ)) * (((L : ℝ) + L) * (128 * H)) :=
        mul_le_mul hs ((div_le_iff₀ hp).mp hr) (Real.sqrt_nonneg _) (by positivity)
      _ = 2^49*x^(3/8:ℝ) * (H*L) := by ring

/-- Three copies of the ambient bound and one of the factor bound control the long length. -/
theorem long_bound {W M Z x : ℝ} (hw : 0 < W) (hm : 0 < M) (hx : 1 ≤ x)
    (hz : 0 ≤ Z) (ha : M ≤ W^4) (hb : M ≤ 4*x) (hc : Z*W ≤ 2^80*M) :
    Z ≤ 2^82*x^(3/4:ℝ) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hpow : (x^(3/4:ℝ))^4 = x^3 := by
    rw [← Real.rpow_mul_natCast hx0,
      show (3/4:ℝ) * ↑(4:ℕ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]
  apply (pow_le_pow_iff_left₀ hz (by positivity) (by decide : (4 : ℕ) ≠ 0)).mp
  apply le_of_mul_le_mul_right _ (pow_pos hw 4)
  calc
    Z^4 * W^4 = (Z*W)^4 := (mul_pow Z W 4).symm
    _ ≤ (2^80*M)^4 := pow_le_pow_left₀ (by positivity) hc 4
    _ = ((2:ℝ)^80)^4 * M^3 * M := by rw [mul_pow, mul_assoc, ← pow_succ]
    _ ≤ (2^80)^4 * (4*x)^3 * W^4 := by gcongr
    _ ≤ ((2^80)^4 * 4^4) * x^3 * W^4 := by
      rw [mul_pow (4:ℝ) x, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by norm_num) (by positivity)) (by positivity)) (by positivity)
    _ = (2^82*x^(3/4:ℝ))^4 * W^4 := by
      rw [← mul_pow, show (2:ℝ)^80 * 4 = 2^82 by norm_num, mul_pow (2^82:ℝ) _, hpow]


end Goldbach19.Collision
