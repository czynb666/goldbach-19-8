import Goldbach19

/-!
# Distinguishing the two coefficients at n = 5

X = 3 gives Y = 12 and P = 3. The global model coefficient is negative
at frequency five. The Mangoldt convolution is nonnegative.
-/

namespace CheckAtFive

open Goldbach19 Goldbach19.ExtendedModel GoldbachDensity GoldbachDensityTransfer
open AddCircle ArithmeticFunction Finset

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem order_three : order 3 = 3 := by
  unfold order
  apply (Nat.floor_eq_iff (Real.sqrt_nonneg _)).mpr
  constructor
  · apply Real.le_sqrt_of_sq_le
    norm_num
  · apply (Real.sqrt_lt (by norm_num) (by norm_num)).mpr
    norm_num

theorem truncation_at_five : truncatedSingular 5 3 = -(1 / 4) := by
  have h : (primesThrough 3).powerset =
      ({∅, {2}, {3}, {2, 3}} : Finset (Finset ℕ)) := by decide
  rw [truncatedSingular, h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [modulusOf, localProduct, localTerm]

theorem distinct_coefficients {w : ℕ → ℂ} (hw : Flat 3 w) :
    fourierCoeff (model w (order 3)) (5 : ℤ) = -1 ∧
    fourierCoeff (model w (order 3)) (5 : ℤ) ≠ (mangoldtConvolution 5 : ℂ) := by
  have hG : fourierCoeff (model w (order 3)) (5 : ℤ) = -1 := by
    rw [order_three]
    have hc := model_coeff (n := 5) hw (by decide) (by decide) 3
    rw [truncation_at_five] at hc
    norm_num at hc
    exact hc
  have hR : 0 ≤ mangoldtConvolution 5 :=
    sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  refine ⟨hG, ?_⟩
  rw [hG]
  intro h
  have he := congrArg Complex.re h
  simp at he
  linarith

/-- A concrete instance, so the hypothesis on w is inhabited. -/
theorem example_at_five :
    ∃ w, Flat 3 w ∧ fourierCoeff (model w (order 3)) (5 : ℤ) ≠
      (mangoldtConvolution 5 : ℂ) := by
  let ψ := fun t : ℝ => if t ≤ 1 / 2 then (1 : ℝ) else 0
  have hψ : Cutoff ψ := by
    constructor
    · exact fun _ _ h => ite_eq_left h
    · intro t ht
      exact ite_eq_right (by linarith)
  have hw := weights_flat (X := 3) hψ (by decide)
  exact ⟨weights ψ 3, hw, (distinct_coefficients hw).2⟩

#check distinct_coefficients
#check example_at_five
#print axioms order_three
#print axioms truncation_at_five
#print axioms distinct_coefficients
#print axioms example_at_five

end CheckAtFive
