import Mathlib

/-! Exact orthogonality and Parseval on every translate of the uniform grid. -/

namespace Goldbach19.Boxes

open AddCircle Finset
open scoped ComplexConjugate

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem fourier_grid (d : ℤ) (j N : ℕ) (t : AddCircle (1 : ℝ)) :
    fourier d (t + (((j : ℝ) / N : ℝ) : AddCircle (1 : ℝ))) =
    fourier d t * fourier d (((1 : ℝ) / N : ℝ) : AddCircle (1 : ℝ)) ^ j := by
  have hj : (((j : ℝ) / N : ℝ) : AddCircle (1 : ℝ)) =
      j • (((1 : ℝ) / N : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one_div]
  rw [hj, fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul, smul_comm d j,
    toCircle_nsmul, Circle.coe_pow]
  rfl

/-- The characters of frequencies in `range N` are orthogonal on any shifted grid. -/
theorem grid_orthogonality {N k l : ℕ} (hN : 0 < N) (hk : k < N) (hl : l < N)
    (t : AddCircle (1 : ℝ)) :
    (∑ j ∈ range N, fourier (k : ℤ) (t + (((j : ℝ) / N : ℝ) : AddCircle (1 : ℝ))) *
      conj (fourier (l : ℤ) (t + (((j : ℝ) / N : ℝ) : AddCircle (1 : ℝ))))) =
      if k = l then (N : ℂ) else 0 := by
  simp_rw [← fourier_neg, ← fourier_add, ← sub_eq_add_neg]
  by_cases hkl : k = l
  · simp only [hkl, sub_self, fourier_zero, ite_true, sum_const, card_range, nsmul_eq_mul,
      mul_one]
  rw [ite_eq_right hkl]
  let x : AddCircle (1 : ℝ) := (((1 : ℝ) / N : ℝ) : AddCircle (1 : ℝ))
  have hx : addOrderOf x = N := addOrderOf_period_div hN
  have hxN : N • x = 0 := by rw [← hx, addOrderOf_nsmul_eq_zero]
  have hne : fourier ((k : ℤ) - l) x ≠ 1 := by
    rw [fourier_apply, Ne, Circle.coe_eq_one, ← toCircle_zero (T := 1),
      (injective_toCircle one_ne_zero).eq_iff, sub_zsmul, natCast_zsmul, natCast_zsmul,
      ← sub_eq_add_neg, sub_eq_zero]
    intro he
    apply hkl
    refine nsmul_injOn_Iio_addOrderOf ?_ ?_ he
    · rwa [Set.mem_Iio, hx]
    · rwa [Set.mem_Iio, hx]
  have hpow : fourier ((k : ℤ) - l) x ^ N = 1 := by
    rw [fourier_apply, ← Circle.coe_pow, ← toCircle_nsmul, smul_comm, hxN, smul_zero,
      toCircle_zero, Circle.coe_one]
  simp_rw [fourier_grid]
  rw [← Finset.mul_sum, geom_sum_eq hne, hpow, sub_self, zero_div, mul_zero]

/-- The total squared modulus on a translated grid is independent of the translate. -/
theorem parseval {N : ℕ} (hN : 0 < N) (w : ℕ → ℂ) (t : AddCircle (1 : ℝ)) :
    (∑ j ∈ range N, ‖∑ k ∈ range N, w k *
        fourier (k : ℤ) (t + (((j : ℝ) / N : ℝ) : AddCircle (1 : ℝ)))‖ ^ 2) =
      (N : ℝ) * ∑ k ∈ range N, ‖w k‖ ^ 2 := by
  let v (k j : ℕ) := fourier (k : ℤ) (t + (((j : ℝ) / N : ℝ) : AddCircle (1 : ℝ)))
  have hpair (k l : ℕ) (hk : k ∈ range N) (hl : l ∈ range N) :
      (∑ j ∈ range N, w k * v k j * (conj (w l) * conj (v l j))) =
        w k * conj (w l) * (if k = l then (N : ℂ) else 0) := by
    rw [← grid_orthogonality hN (mem_range.mp hk) (mem_range.mp hl) t, Finset.mul_sum]
    exact sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, map_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [Finset.sum_comm, sum_eq_single_of_mem k hk]
  · rw [hpair k k hk hk, ite_eq_left rfl, mul_comm]
  · intro l hl hlk
    rw [hpair k l hk hl, ite_eq_right hlk.symm, mul_zero]


end Goldbach19.Boxes
