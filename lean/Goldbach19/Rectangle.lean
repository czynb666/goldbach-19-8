import Mathlib

namespace Goldbach19.Boxes

open ArithmeticFunction Finset

/-- A dyadically supported factor turns a weighted Dirichlet convolution into
a rectangular double sum. The weight at zero is immaterial. -/
theorem rectangle (Y W : ℕ) (hw0 : 0 < W) (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ)
    (hw : ∀ n, Y ≤ n → w n = 0)
    (hf : ∀ k, f k ≠ 0 → W ≤ k ∧ k < 2*W) :
    (∑ n ∈ range Y, (((f*g) n:ℝ):ℂ) * w n) =
      ∑ m ∈ Icc 1 Y, (g m:ℂ) * ∑ k ∈ Ico W (2*W), (f k:ℂ) * w (k*m) := by
  let R := Ico W (2*W) ×ˢ Icc 1 Y
  let P : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  let F : ℕ × ℕ → ℂ := fun p => ((f p.1 * g p.2 : ℝ) : ℂ) * w (P p)
  calc
    _ = ∑ n ∈ range Y, ∑ p ∈ R with P p = n, F p := by
      refine sum_congr rfl fun n hn => ?_
      rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, sum_mul]
      trans ∑ p ∈ n.divisorsAntidiagonal, F p
      · refine sum_congr rfl fun p hp => ?_
        have he : P p = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
        simp only [F, he]
      symm
      apply sum_subset
      · intro p hp
        obtain ⟨hpR, he⟩ := mem_filter.mp hp
        obtain ⟨hk, hm⟩ := mem_product.mp hpR
        have hpos : 0 < P p :=
          Nat.mul_pos (hw0.trans_le (mem_Ico.mp hk).1) (mem_Icc.mp hm).1
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨he, he ▸ hpos.ne'⟩
      · intro p hp hmiss
        have hzero : f p.1 = 0 := by
          by_contra hne
          have hm := Nat.snd_mem_divisors_of_mem_antidiagonal hp
          obtain ⟨hd, hn0⟩ := Nat.mem_divisors.mp hm
          have hle := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd).trans (mem_range.mp hn).le
          exact hmiss (mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr (hf _ hne),
            mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm, hle⟩⟩,
            (Nat.mem_divisorsAntidiagonal.mp hp).1⟩)
        simp [F, hzero]
    _ = ∑ p ∈ R with P p ∈ range Y, F p := sum_fiberwise_eq_sum_filter R (range Y) P F
    _ = ∑ p ∈ R, F p := by
      refine sum_subset (filter_subset _ _) fun p hp hmiss => ?_
      have hy : Y ≤ P p := le_of_not_gt fun h => hmiss (mem_filter.mpr ⟨hp, mem_range.mpr h⟩)
      simp [F, hw _ hy]
    _ = _ := by
      rw [sum_product_right]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [F, P, Complex.ofReal_mul]
      ac_rfl


end Goldbach19.Boxes
