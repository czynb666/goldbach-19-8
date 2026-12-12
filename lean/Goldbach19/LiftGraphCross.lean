import Goldbach19.LiftGraphKernel

/-! # A spectral bound for weighted pairs of nearby cells -/

namespace Goldbach19.LiftGraph

open AddCircle Sample Finset
open scoped ComplexConjugate

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Keep the signed gap on both sides of the cross term. The second wave
is conjugated because the kernel is evaluated at a difference of phases. -/
private theorem cross_expand (K L s t : ℕ) (w : ℕ → ℝ) :
    ((∑ b ∈ range K ×ˢ range K, w b.1 * w b.2 *
      tagKernel L (s • center K b.1 - t • center K b.2) : ℝ) : ℂ) =
      ∑ a ∈ range L ×ˢ range L, wave K w s a * conj (wave K w t a) := by
  have hk (z : AddCircle (1:ℝ)) : (tagKernel L z : ℂ) =
      ∑ a ∈ range L ×ˢ range L, fourier ((a.1:ℤ) - a.2) z := by
    rw [tagKernel, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
      sum_mul_sum, sum_product]
    simp only [sub_eq_add_neg, fourier_add, fourier_neg]
  have hsub (d : ℤ) (x y : AddCircle (1:ℝ)) :
      fourier d (x - y) = fourier d x * conj (fourier d y) := by
    rw [← fourier_neg, sub_eq_add_neg, fourier_apply, fourier_apply, fourier_apply,
      zsmul_add, smul_neg, neg_smul, toCircle_add, Circle.coe_mul]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, hk, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_product, wave, wave, map_sum, sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hsub, map_mul, Complex.conj_ofReal]
  exact mul_mul_mul_comm _ _ _ _

private theorem cross_sq (K L s t : ℕ) (w : ℕ → ℝ) :
    (4 / (L:ℝ)^2 * ∑ b ∈ range K ×ˢ range K, w b.1 * w b.2 *
      tagKernel L (s • center K b.1 - t • center K b.2))^2 ≤
      specCost K L w s * specCost K L w t := by
  have h := norm_sum_le (range L ×ˢ range L) fun a => wave K w s a * conj (wave K w t a)
  simp only [norm_mul, Complex.norm_conj] at h
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq _ (fun a => ‖wave K w s a‖) (fun a => ‖wave K w t a‖))
  rw [← cross_expand, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hsq
  unfold specCost
  rw [mul_pow, mul_mul_mul_comm (4 / (L:ℝ)^2) _ (4 / (L:ℝ)^2), ← sq]
  exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)

/-- The close pairs may be any subset of the grid square. No separation
or primality condition on the two labels is needed. -/
theorem specCost_pair {K S s t : ℕ} {w : ℕ → ℝ} {D : Finset (ℕ × ℕ)}
    (hK : 0 < K) (hS : 0 < S) (hw : ∀ i ∈ range K, 0 ≤ w i)
    (hD : D ⊆ range K ×ˢ range K)
    (hclose : ∀ b ∈ D, ‖s • center K b.1 - t • center K b.2‖ ≤ 4 * (S:ℝ) / K) :
    (∑ b ∈ D, w b.1 * w b.2)^2 ≤
      specCost K (spanLen K S) w s * specCost K (spanLen K S) w t := by
  let L := spanLen K S
  let z (b : ℕ × ℕ) := s • center K b.1 - t • center K b.2
  have hB : 0 < (K:ℝ) / (4*S) := by positivity
  have hL : 0 < L := Nat.ceil_pos.mpr (div_pos hB (by norm_num))
  have hW : ∀ b ∈ range K ×ˢ range K, 0 ≤ w b.1 * w b.2 := fun b hb =>
    mul_nonneg (hw _ (mem_product.mp hb).1) (hw _ (mem_product.mp hb).2)
  refine le_trans ?_ (cross_sq K L s t w)
  refine pow_le_pow_left₀ (sum_nonneg fun b hb => hW b (hD hb)) ?_ 2
  rw [mul_sum]
  calc
    _ ≤ ∑ b ∈ D, 4 / (L:ℝ)^2 * (w b.1 * w b.2 * tagKernel L (z b)) := by
      refine sum_le_sum fun b hb => ?_
      have hz : ‖z b‖ ≤ 1 / ((K:ℝ) / (4*S)) := by
        rw [one_div_div]
        exact hclose b hb
      rw [mul_left_comm, div_mul_eq_mul_div]
      exact le_mul_of_one_le_right (hW b (hD hb))
        ((one_le_div (by positivity)).mpr (tagKernel_lower hB hz))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hD fun b hb _ =>
      mul_nonneg (by positivity) (mul_nonneg (hW b hb) (tagKernel_nonneg _ _))

end Goldbach19.LiftGraph
