import Goldbach19.DampedPrefix

/-! # A compactly supported cutoff via summation by parts -/

namespace Goldbach19.Damped

open GoldbachDensity GoldbachDensityCircle ExtendedModel AddCircle Finset MeasureTheory
open scoped NNReal

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem abel (a : ℕ → ℂ) (w : ℕ → ℝ) (N : ℕ) (h : w N = 0) :
    ∑ j ∈ range N, (w j : ℂ) * a j =
      ∑ m ∈ range N, ((w m : ℂ) - (w (m+1) : ℂ)) * ∑ j ∈ range (m+1), a j := by
  let v (j : ℕ) := (w j : ℂ) * ∑ k ∈ range j, a k
  have ht : ∑ j ∈ range N, (v (j+1) - v j) = 0 := by
    rw [sum_range_sub]
    simp [v,h]
  conv_rhs => rw [← add_zero (∑ _ ∈ _, _), ← ht, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold v
  rw [sum_range_succ]
  ring

variable {ψ : ℝ → ℝ} {K : ℝ≥0} {X : ℕ}

theorem abel_energy (hψ : Cutoff ψ) (hK : LipschitzOnWith K ψ (Set.Icc 0 1))
    (hX : 0 < X) (a : ℕ → ℂ) :
    ‖∑ j ∈ range (4*X), (ψ ((j:ℝ)/(4*X)) : ℂ) * a j‖^2 ≤
      (K:ℝ)^2 / X * ∑ m ∈ range (4*X), ‖∑ j ∈ range (m+1), a j‖^2 := by
  let w (j : ℕ) := ψ ((j:ℝ)/(4*X))
  let d (j : ℕ) := (w j : ℂ) - (w (j+1) : ℂ)
  let p (m : ℕ) := ∑ j ∈ range (m+1), a j
  have h4 : 0 < 4*(X:ℝ) := by positivity
  have he : w (4*X) = 0 := by
    apply hψ.zero
    push_cast
    exact (one_le_div h4).mpr le_rfl
  have hm (m : ℕ) (h : m ≤ 4*X) : (m:ℝ)/(4*X) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one h4).mpr (by exact_mod_cast h)⟩
  have hd (m : ℕ) (h : m ∈ range (4*X)) : ‖d m‖ ≤ (K:ℝ)/(4*X) := by
    have hl := mem_range.mp h
    have hh := hK.dist_le_mul _ (hm m hl.le) _ (hm (m+1) hl)
    rw [Real.dist_eq, Real.dist_eq, Nat.cast_add, Nat.cast_one, ← sub_div,
      show (m:ℝ) - (m + 1) = -1 by ring, abs_div, abs_neg, abs_one, abs_of_pos h4,
      ← mul_div_assoc, mul_one] at hh
    unfold d
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    unfold w
    push_cast
    exact hh
  have hb : ∑ m ∈ range (4*X), ‖d m‖^2 ≤ (K:ℝ)^2 / X := by
    apply (sum_le_sum fun m h => pow_le_pow_left₀ (norm_nonneg _) (hd m h) 2).trans
    rw [sum_const, nsmul_eq_mul, card_range]
    push_cast
    field_simp
    nlinarith [sq_nonneg (K:ℝ)]
  change ‖∑ j ∈ range (4*X), (w j : ℂ) * a j‖^2 ≤ _
  rw [abel a w _ he]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul]
  apply (sum_mul_sq_le_sq_mul_sq (range (4*X)) (fun m => ‖d m‖) (fun m => ‖p m‖)).trans
  exact mul_le_mul_of_nonneg_right hb (sum_nonneg fun _ _ => sq_nonneg _)


theorem cutoff_bound (hψ : Cutoff ψ) (hK : LipschitzOnWith K ψ (Set.Icc 0 1))
    (hX : 4096 ≤ X) {a : ℕ → ℂ} (ha : Summable (fun n => ‖damp X a n‖))
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ s : ℝ, ‖positiveFrequencySeries (damp X a) (s : AddCircle (1:ℝ))‖ ≤
      C * (X:ℝ) ^ (2/3 : ℝ) * (X:ℝ) ^ (1/144 : ℝ) * Real.sqrt (1 + X * |s|)) :
    ‖∑ j ∈ range (4*X), (ψ ((j:ℝ)/(4*X)) : ℂ) * a j‖ ≤
      (K:ℝ) * Real.exp 4 * 68 * C * (X:ℝ) ^ (65/96 : ℝ) := by
  have hX' : 4096 ≤ (X:ℝ) := by exact_mod_cast hX
  have hxn : 0 < X := by omega
  have hx : 0 < (X:ℝ) := by positivity
  have he : ((X:ℝ) ^ (2/3 : ℝ))^2 * ((X:ℝ) ^ (1/144 : ℝ))^2 * (X:ℝ) ^ (1/144 : ℝ) =
      ((X:ℝ) ^ (65/96 : ℝ))^2 := by
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le,
      ← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx]
    norm_num
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply (abel_energy hψ hK hxn a).trans
  apply (mul_le_mul_of_nonneg_left ((prefix_energy hx ha (4*X) (by push_cast; exact le_rfl)).trans
    (mul_le_mul_of_nonneg_left (weighted_integral hX' h) (sq_nonneg _))) (by positivity)).trans
  calc
    _ = 4608 * ((K:ℝ) * Real.exp 4 * C)^2 * (((X:ℝ) ^ (2/3 : ℝ))^2 *
          ((X:ℝ) ^ (1/144 : ℝ))^2 * (X:ℝ) ^ (1/144 : ℝ)) := by field_simp
    _ ≤ 68^2 * ((K:ℝ) * Real.exp 4 * C)^2 * ((X:ℝ) ^ (65/96 : ℝ))^2 := by
      rw [he]
      gcongr
      norm_num
    _ = _ := by ring

end Goldbach19.Damped
