import Goldbach19.FourierTransfer

/-!
# Fourier coefficients of the extended model in Section 7

The inputs are the coefficients of the smooth unweighted sum T. They vanish
at frequency zero and equal one on [1, 2X]. Each translate of T² is taken
on the whole circle. The term at q = 0 is the empty sum.
-/

namespace Goldbach19.ExtendedModel

open Finset MeasureTheory AddCircle ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Coefficients of the positive-frequency model through frequency 2X. -/
structure Flat (X : ℕ) (w : ℕ → ℂ) : Prop where
  summable : Summable fun j => ‖w j‖
  zero : w 0 = 0
  one : ∀ j : ℕ, 0 < j → j ≤ 2 * X → w j = 1

noncomputable def square (w : ℕ → ℂ) (t : AddCircle (1 : ℝ)) : ℂ :=
  positiveFrequencySeries w t ^ 2

/-- Both summands are positive, so the coefficient is n−1. -/
theorem square_coeff {X n : ℕ} {w : ℕ → ℂ} (hw : Flat X w) (hn : 0 < n) (hx : n ≤ 2 * X) :
    fourierCoeff (square w) (n : ℤ) = (n : ℂ) - 1 := by
  unfold square
  rw [square_series_coefficient hw.summable, sum_range_succ, Nat.sub_self, hw.zero, mul_zero,
    add_zero]
  obtain _ | k := n
  · omega
  rw [sum_range_succ', hw.zero, zero_mul, add_zero]
  have he : (∑ j ∈ range k, w (j + 1) * w (k + 1 - (j + 1))) = ∑ _j ∈ range k, (1 : ℂ) := by
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [hw.one _ (by omega) (by omega), hw.one _ (by omega) (by omega), one_mul]
  rw [he]
  simp

noncomputable def translate (w : ℕ → ℂ) (q a : ℕ) (t : AddCircle (1 : ℝ)) : ℂ :=
  (((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) ^ 2 *
    square w (t - (arcCenter (q,a) : AddCircle (1 : ℝ)))

noncomputable def block (w : ℕ → ℂ) (q : ℕ) :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q), translate w q a

/-- G in Section 7. The truncation is by denominator. -/
noncomputable def model (w : ℕ → ℂ) (P : ℕ) :=
  ∑ q ∈ range (P + 1), block w q

variable {X : ℕ} {w : ℕ → ℂ}

private theorem translate_integrable (hw : Flat X w) (q a : ℕ) :
    Integrable (translate w q a) haarAddCircle := by
  have hc : Continuous (translate w q a) :=
    continuous_const.mul (((series_continuous hw.summable).pow 2).comp
      (continuous_id.sub continuous_const))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem block_integrable (hw : Flat X w) (q : ℕ) :
    Integrable (block w q) haarAddCircle :=
  integrable_finsetSum' _ (fun a _ => translate_integrable hw q a)

theorem model_integrable (hw : Flat X w) (P : ℕ) :
    Integrable (model w P) haarAddCircle :=
  integrable_finsetSum' _ (fun q _ => block_integrable hw q)

private theorem phase (q a n : ℕ) :
    fourier (-(n : ℤ)) (arcCenter (q,a) : AddCircle (1 : ℝ)) = rationalPhase n q a := by
  rw [fourier_coe_apply, rationalPhase, arcCenter]
  push_cast
  congr 1
  ring

theorem model_coeff {n : ℕ} (hw : Flat X w) (hn : 0 < n) (hx : n ≤ 2 * X) (P : ℕ) :
    fourierCoeff (model w P) (n : ℤ) =
      (((n : ℝ) - 1) * truncatedSingular n P : ℝ) := by
  rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast,
    ← sum_ramanujanMass, model, fourierCoeff.sum _ _ (fun q _ => block_integrable hw q),
    Finset.sum_apply, Finset.mul_sum]
  apply sum_congr rfl
  intro q _
  rw [block, fourierCoeff.sum _ _ (fun a _ => translate_integrable hw q a), Finset.sum_apply,
    ramanujanMass, Finset.mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  unfold translate
  rw [fourierCoeff.const_mul, fourierCoeff_translate, phase, square_coeff hw hn hx]
  ring

end Goldbach19.ExtendedModel
