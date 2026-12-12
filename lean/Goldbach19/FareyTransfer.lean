import Goldbach19.ExtendedModel
import Goldbach19.RankinTail
import Goldbach19.ModelError

/-!
# Transfer for the fixed extended model

The contribution of the Fourier coefficients of G is proved here, without
GRH. The remaining three moment estimates on the circle are hypotheses.
The cell assignment is a parameter. It must be supplied for each scale.
-/

namespace Goldbach19.ExtendedModel

open Finset MeasureTheory AddCircle ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle GoldbachDensityTransfer

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The fourth term of the Fourier transfer. This is a bound for G alone. -/
theorem coefficient_error :
    ∃ K : ℝ, 0 < K ∧ ∀ (X P : ℕ), 0 < X → X ≤ P ^ 2 → ∀ w, Flat X w →
      ∑ n ∈ Ioc X (2 * X),
        ‖fourierCoeff (model w P) (n : ℤ) - (((n : ℝ) * singularSeries n : ℝ) : ℂ)‖ ^ 2 ≤
          K * (X : ℝ) ^ (19 / 8 : ℝ) := by
  obtain ⟨K, hK, hb⟩ := model_error_of_tail rankin_tail
  refine ⟨K, hK, fun X P hX hXP w hw => le_trans (le_of_eq ?_) (hb X P hX hXP)⟩
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hnx, hn2⟩ := mem_Ioc.mp hn
  rw [model_coeff hw (hX.trans hnx) hn2, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The integer scale of the paper, with Y = 4X. -/
noncomputable def order (X : ℕ) := ⌊Real.sqrt (4 * (X : ℝ))⌋₊

/-- The two properties of the smooth cutoff used in this transfer. -/
structure Cutoff (ψ : ℝ → ℝ) : Prop where
  one : ∀ t, 0 ≤ t → t ≤ 1 / 2 → ψ t = 1
  zero : ∀ t, 1 ≤ t → ψ t = 0

noncomputable def weights (ψ : ℝ → ℝ) (X j : ℕ) : ℂ :=
  if j = 0 then 0 else (ψ ((j : ℝ) / (4 * X)) : ℂ)

noncomputable def primeWeights (ψ : ℝ → ℝ) (X j : ℕ) : ℂ :=
  (vonMangoldt j : ℂ) * weights ψ X j

variable {ψ : ℝ → ℝ} {X : ℕ}

private theorem weights_vanish (hψ : Cutoff ψ) (hX : 0 < X) (j : ℕ)
    (hj : j ∉ range (4 * X)) : weights ψ X j = 0 := by
  have hx : 0 < (4 : ℝ) * X := by positivity
  have hh : (4 : ℝ) * X ≤ j := by exact_mod_cast (not_lt.mp (mt mem_range.mpr hj))
  simp [weights, hψ.zero _ ((one_le_div hx).mpr hh)]

theorem weights_flat (hψ : Cutoff ψ) (hX : 0 < X) : Flat X (weights ψ X) := by
  constructor
  · apply summable_of_ne_finset_zero (s := range (4 * X))
    intro j hj
    rw [weights_vanish hψ hX j hj, norm_zero]
  · simp [weights]
  · intro j hj hj2
    have hh : (j : ℝ) ≤ 2 * X := by exact_mod_cast hj2
    have hhalf : (j : ℝ) / (4 * X) ≤ 1 / 2 :=
      (div_le_iff₀ (by positivity : 0 < (4 : ℝ) * X)).mpr (by linarith)
    simp [weights, hj.ne', hψ.one _ (by positivity) hhalf]

theorem primeWeights_summable (hψ : Cutoff ψ) (hX : 0 < X) :
    Summable fun j => ‖primeWeights ψ X j‖ := by
  apply summable_of_ne_finset_zero (s := range (4 * X))
  intro j hj
  simp [primeWeights, weights_vanish hψ hX j hj]

theorem primeWeights_flat (hψ : Cutoff ψ) (hX : 0 < X) (j : ℕ) (hj : j ≤ 2 * X) :
    primeWeights ψ X j = (vonMangoldt j : ℂ) := by
  by_cases h : j = 0
  · simp [h, primeWeights]
  · rw [primeWeights, (weights_flat hψ hX).one _ (Nat.pos_of_ne_zero h) hj, mul_one]

/-- The formula for the local model, given a cell assignment to (q,a).
No smoothness of the boundaries is used in the algebraic transfer. -/
noncomputable def localModel (ψ : ℝ → ℝ) (X : ℕ)
    (cell : AddCircle (1 : ℝ) → ℕ × ℕ) (t : AddCircle (1 : ℝ)) : ℂ :=
  (((moebius (cell t).1 : ℤ) : ℂ) / ((cell t).1.totient : ℂ)) *
    positiveFrequencySeries (weights ψ X) (t - (arcCenter (cell t) : AddCircle (1 : ℝ)))

noncomputable def discrepancy (ψ : ℝ → ℝ) (X : ℕ)
    (cell : AddCircle (1 : ℝ) → ℕ × ℕ) (t : AddCircle (1 : ℝ)) : ℂ :=
  positiveFrequencySeries (primeWeights ψ X) t - localModel ψ X cell t

/-- Precisely the remaining three estimates, including the integrability
needed for Bessel. The formula for the extended model is fixed, as are
the prime weights, the local model and the discrepancy at a given cell map. -/
def ThreeMoments (ψ : ℝ → ℝ) (X : ℕ) (cell : AddCircle (1 : ℝ) → ℕ × ℕ)
    (B : ℝ) : Prop :=
  let D := discrepancy ψ X cell
  let M := localModel ψ X cell
  let G := model (weights ψ X) (order X)
  MemLp (fun t => D t ^ 2) 2 haarAddCircle ∧
  MemLp (fun t => M t * D t) 2 haarAddCircle ∧
  MemLp (fun t => M t ^ 2 - G t) 2 haarAddCircle ∧
  (∫ t, ‖D t‖ ^ 4 ∂haarAddCircle) ≤ B ∧
  (∫ t, ‖M t * D t‖ ^ 2 ∂haarAddCircle) ≤ B ∧
  (∫ t, ‖M t ^ 2 - G t‖ ^ 2 ∂haarAddCircle) ≤ B

/-- A finite transfer uniform in the cutoff and the cell assignment.
The coefficient error is absorbed using the proved uniform constant K. -/
theorem finite_transfer :
    ∃ K : ℝ, 0 < K ∧ ∀ (ψ : ℝ → ℝ), Cutoff ψ → ∀ X : ℕ, 0 < X →
      ∀ cell B, ThreeMoments ψ X cell B →
        ∑ n ∈ Ioc X (2 * X), (mangoldtConvolution n - (n : ℝ) * singularSeries n) ^ 2 ≤
          5 * (4 * B + K * (X : ℝ) ^ (19 / 8 : ℝ)) := by
  obtain ⟨K, hK, hcoeff⟩ := coefficient_error
  refine ⟨K, hK, ?_⟩
  intro ψ hψ X hX cell B h
  let D := discrepancy ψ X cell
  let M := localModel ψ X cell
  let G := model (weights ψ X) (order X)
  have split (t) : positiveFrequencySeries (primeWeights ψ X) t = D t + M t :=
    (sub_add_cancel _ _).symm
  obtain ⟨hD, hMix, hRest, h₁, h₂, h₃⟩ := h
  have hw := weights_flat hψ hX
  have h₄ := hcoeff X (order X) hX (scale_square X) _ hw
  apply (FourierTransfer.dyadic_fourier_bound X _ (primeWeights_summable hψ hX)
    (primeWeights_flat hψ hX) D M G split hD hMix hRest (model_integrable hw _)).trans
  dsimp only [D, M, G]
  linarith only [h₁, h₂, h₃, h₄]

/-- This assumption still requires a choice of cells and analytic estimates
at every sufficiently large scale. No GRH-to-moment proof is claimed. -/
def MomentInput (ψ : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ A : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∃ cell,
    ThreeMoments ψ X cell (A * (X : ℝ) ^ (19 / 8 + ε))

theorem mean_square_of_three_moments (hψ : Cutoff ψ) {ε : ℝ} (hε : 0 < ε)
    (h : MomentInput ψ ε) :
    ∃ A : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      ∑ n ∈ Ioc X (2 * X), (mangoldtConvolution n - (n : ℝ) * singularSeries n) ^ 2 ≤
        A * (X : ℝ) ^ (19 / 8 + ε) := by
  obtain ⟨K, hK, htransfer⟩ := finite_transfer
  obtain ⟨A, N, hb⟩ := h
  refine ⟨5 * (4 * A + K), max 1 N, ?_⟩
  intro X hX
  obtain ⟨hx, hn⟩ := max_le_iff.mp hX
  obtain ⟨cell, hc⟩ := hb X hn
  apply (htransfer ψ hψ X hx cell _ hc).trans
  have hp : (X : ℝ) ^ (19 / 8 : ℝ) ≤ (X : ℝ) ^ (19 / 8 + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by linarith)
  linarith only [mul_le_mul_of_nonneg_left hp hK.le]

theorem exceptionalCount_of_three_moments (hψ : Cutoff ψ) {ε : ℝ} (hε : 0 < ε)
    (h : MomentInput ψ ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε) :=
  exceptionalCount_of_meanSquare19_8 hε (mean_square_of_three_moments hψ hε h)

end Goldbach19.ExtendedModel
