import Goldbach19.GoldbachTransfer

/-!
# The Fourier step for the dyadic Goldbach mean square

This module works with Haar probability measure on the unit circle.
It uses Bessel's inequality from the included Goldbach dependency. The
model, its approximation and the analytic estimates remain inputs.
-/

namespace Goldbach19.FourierTransfer

open Finset MeasureTheory AddCircle ArithmeticFunction
open GoldbachDensityTransfer GoldbachDensityCircle

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- On the required frequency range, modifying the weight above twice
the dyadic scale does not affect the convolution. -/
theorem flat_weight_coefficient (X : ℕ) (w : ℕ → ℂ)
    (hw : Summable (fun n => ‖w n‖))
    (hflat : ∀ j ≤ 2 * X, w j = (vonMangoldt j : ℂ))
    {n : ℕ} (hn : n ≤ 2 * X) :
    fourierCoeff (fun t => positiveFrequencySeries w t ^ 2) (n : ℤ) =
      (mangoldtConvolution n : ℂ) := by
  rw [square_series_coefficient hw, mangoldtConvolution]
  push_cast
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [hflat j (by omega), hflat (n - j) (by omega)]

private theorem norm_five (a b c d : ℂ) :
    ‖a + b + b + c + d‖ ^ 2 ≤
      5 * (‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have ht : ‖a + b + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    linarith only [norm_add_le a b, norm_add_le (a+b) b,
      norm_add_le (a+b+b) c, norm_add_le (a+b+b+c) d]
  apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
  linarith only [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖),
    sq_nonneg (‖a‖ - ‖d‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖),
    sq_nonneg (‖c‖ - ‖d‖)]

/-- The finite estimate of Section 7, for arbitrary models M and G.
The four terms are the fourth moment, the mixed moment, the cost of
extending the local model, and the remaining coefficient error. -/
theorem dyadic_fourier_bound (X : ℕ) (w : ℕ → ℂ)
    (hw : Summable (fun n => ‖w n‖))
    (hflat : ∀ j ≤ 2 * X, w j = (vonMangoldt j : ℂ))
    (D M G : AddCircle (1 : ℝ) → ℂ)
    (hsplit : ∀ t, positiveFrequencySeries w t = D t + M t)
    (hD : MemLp (fun t => D t ^ 2) 2 haarAddCircle)
    (hMix : MemLp (fun t => M t * D t) 2 haarAddCircle)
    (hRest : MemLp (fun t => M t ^ 2 - G t) 2 haarAddCircle)
    (hG : Integrable G haarAddCircle) :
    ∑ n ∈ Ioc X (2 * X), (mangoldtConvolution n - (n : ℝ) * singularSeries n) ^ 2 ≤
      5 * ((∫ t, ‖D t‖ ^ 4 ∂haarAddCircle) +
        2 * (∫ t, ‖M t * D t‖ ^ 2 ∂haarAddCircle) +
        (∫ t, ‖M t ^ 2 - G t‖ ^ 2 ∂haarAddCircle) +
        ∑ n ∈ Ioc X (2 * X),
          ‖fourierCoeff G (n : ℤ) - (((n : ℝ) * singularSeries n : ℝ) : ℂ)‖ ^ 2) := by
  let A := fun t => D t ^ 2
  let B := fun t => M t * D t
  let C := fun t => M t ^ 2 - G t
  have ha : Integrable A haarAddCircle := hD.integrable (by norm_num)
  have hb : Integrable B haarAddCircle := hMix.integrable (by norm_num)
  have hc : Integrable C haarAddCircle := hRest.integrable (by norm_num)
  have hf : (fun t => positiveFrequencySeries w t ^ 2) = A + B + B + C + G := by
    funext t
    simp only [A, B, C, Pi.add_apply, hsplit]
    ring
  let E := Ioc X (2 * X)
  let err := fun n : ℕ => fourierCoeff G (n : ℤ) - (((n : ℝ) * singularSeries n : ℝ) : ℂ)
  have hstep (n : ℕ) (hn : n ∈ E) :
      (mangoldtConvolution n - (n : ℝ) * singularSeries n) ^ 2 ≤
        5 * (‖fourierCoeff A (n : ℤ)‖ ^ 2 + 2 * ‖fourierCoeff B (n : ℤ)‖ ^ 2 +
              ‖fourierCoeff C (n : ℤ)‖ ^ 2 + ‖err n‖ ^ 2) := by
    have hcoeff := flat_weight_coefficient X w hw hflat (mem_Ioc.mp hn).2
    rw [hf, fourierCoeff.add (((ha.add hb).add hb).add hc) hG,
      fourierCoeff.add ((ha.add hb).add hb) hc, fourierCoeff.add (ha.add hb) hb,
      fourierCoeff.add ha hb] at hcoeff
    simp only [Pi.add_apply] at hcoeff
    have hid : (((mangoldtConvolution n - (n : ℝ) * singularSeries n : ℝ)) : ℂ) =
        fourierCoeff A (n : ℤ) + fourierCoeff B (n : ℤ) + fourierCoeff B (n : ℤ) +
          fourierCoeff C (n : ℤ) + err n := by
      rw [Complex.ofReal_sub, ← hcoeff]
      unfold err
      ring
    have hz := norm_five (fourierCoeff A (n : ℤ)) (fourierCoeff B (n : ℤ))
      (fourierCoeff C (n : ℤ)) (err n)
    rwa [← hid, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hz
  apply (sum_le_sum hstep).trans
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have hfirst : ∑ n ∈ E, ‖fourierCoeff A (n : ℤ)‖ ^ 2 ≤
      ∫ t, ‖D t‖ ^ 4 ∂haarAddCircle := by
    apply (nat_fourier_bessel E A hD).trans
    exact le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun t => by
      dsimp [A]
      rw [norm_pow, ← pow_mul]))
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add (add_le_add hfirst
      (mul_le_mul_of_nonneg_left (nat_fourier_bessel E B hMix) (by norm_num)))
      (nat_fourier_bessel E C hRest)) _) (by norm_num)

/-- The four estimates at one scale. B can be any common upper bound.
No regularity of the circle partition beyond the stated integrability
conditions is used by the transfer. -/
def HasFourierBounds (X : ℕ) (B : ℝ) : Prop :=
  ∃ (w : ℕ → ℂ) (D M G : AddCircle (1 : ℝ) → ℂ),
    Summable (fun n => ‖w n‖) ∧
    (∀ j ≤ 2 * X, w j = (vonMangoldt j : ℂ)) ∧
    (∀ t, positiveFrequencySeries w t = D t + M t) ∧
    MemLp (fun t => D t ^ 2) 2 haarAddCircle ∧
    MemLp (fun t => M t * D t) 2 haarAddCircle ∧
    MemLp (fun t => M t ^ 2 - G t) 2 haarAddCircle ∧
    Integrable G haarAddCircle ∧
    (∫ t, ‖D t‖ ^ 4 ∂haarAddCircle) ≤ B ∧
    (∫ t, ‖M t * D t‖ ^ 2 ∂haarAddCircle) ≤ B ∧
    (∫ t, ‖M t ^ 2 - G t‖ ^ 2 ∂haarAddCircle) ≤ B ∧
    (∑ n ∈ Ioc X (2 * X),
      ‖fourierCoeff G (n : ℤ) - (((n : ℝ) * singularSeries n : ℝ) : ℂ)‖ ^ 2) ≤ B

/-- Finite estimate in the notation of the unsmoothed real convolution. -/
theorem mean_square_of_fourier_bounds {X : ℕ} {B : ℝ} (h : HasFourierBounds X B) :
    ∑ n ∈ Ioc X (2 * X), (mangoldtConvolution n - (n : ℝ) * singularSeries n) ^ 2 ≤
      25 * B := by
  obtain ⟨w, D, M, G, hw, hflat, hsplit, hD, hMix, hRest, hG, h₁, h₂, h₃, h₄⟩ := h
  apply (dyadic_fourier_bound X w hw hflat D M G hsplit hD hMix hRest hG).trans
  linarith only [h₁, h₂, h₃, h₄]

/-- Conditional exceptional count from four analytic estimates.
Proving the estimates for the Farey model under GRH remains analytic work. -/
theorem exceptionalCount_of_fourier_bounds {ε : ℝ} (hε : 0 < ε)
    (h : ∃ A : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      HasFourierBounds X (A * (X : ℝ) ^ (19 / 8 + ε))) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε) := by
  obtain ⟨A, N, h⟩ := h
  apply exceptionalCount_of_meanSquare19_8 hε
  refine ⟨25 * A, N, fun X hX => ?_⟩
  rw [mul_assoc]
  exact mean_square_of_fourier_bounds (h X hX)

#check dyadic_fourier_bound
#check exceptionalCount_of_fourier_bounds
#print axioms flat_weight_coefficient
#print axioms dyadic_fourier_bound
#print axioms mean_square_of_fourier_bounds
#print axioms exceptionalCount_of_fourier_bounds

end Goldbach19.FourierTransfer
