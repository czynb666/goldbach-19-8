import Goldbach19.FourierTransfer

/-!
# The strength of a free choice of Fourier model

With an unrestricted choice of model the eventual four-bound hypothesis
is equivalent to the eventual mean-square hypothesis. In particular,
the forward transfer does not by itself reduce the analytic task.
-/

namespace Goldbach19.FourierTransfer

open Finset MeasureTheory AddCircle ArithmeticFunction
open GoldbachDensityTransfer GoldbachDensityCircle

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Put the whole sum in M. The fourth term then equals the original
squared error, while the first three vanish. -/
theorem fourier_bounds_of_mean_square {X : ℕ} {B : ℝ}
    (h : ∑ n ∈ Ioc X (2 * X), (mangoldtConvolution n - (n : ℝ) * singularSeries n) ^ 2 ≤ B) :
    HasFourierBounds X B := by
  let w := fun j : ℕ => if j ≤ 2 * X then (vonMangoldt j : ℂ) else 0
  have hw : Summable (fun j => ‖w j‖) := by
    apply summable_of_ne_finset_zero (s := range (2 * X + 1))
    intro j hj
    simp only [mem_range] at hj
    simp [w, show ¬ j ≤ 2 * X by omega]
  have hflat (j : ℕ) (hj : j ≤ 2 * X) : w j = (vonMangoldt j : ℂ) := ite_eq_left hj
  have hB : 0 ≤ B := (sum_nonneg fun _ _ => sq_nonneg _).trans h
  let M := positiveFrequencySeries w
  refine ⟨w, fun _ => 0, M, fun t => M t ^ 2, hw, hflat, fun t => (zero_add _).symm,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · exact ((series_continuous hw).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · simpa using hB
  · simpa using hB
  · simpa using hB
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun n hn => ?_
  unfold M
  rw [flat_weight_coefficient X w hw hflat (mem_Ioc.mp hn).2, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The same quantifiers and exponent as in the two exceptional-set
implications. The unrestricted witnesses give no saving in the exponent.
This equivalence does not assert either side. -/
theorem eventual_fourier_bounds_iff (ε : ℝ) :
    (∃ A : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      HasFourierBounds X (A * (X : ℝ) ^ (19 / 8 + ε))) ↔
    (∃ A : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      ∑ n ∈ Ioc X (2 * X), (mangoldtConvolution n - (n : ℝ) * singularSeries n) ^ 2 ≤
        A * (X : ℝ) ^ (19 / 8 + ε)) := by
  constructor
  · rintro ⟨A, N, h⟩
    refine ⟨25 * A, N, fun X hX => ?_⟩
    rw [mul_assoc]
    exact mean_square_of_fourier_bounds (h X hX)
  · rintro ⟨A, N, h⟩
    exact ⟨A, N, fun X hX => fourier_bounds_of_mean_square (h X hX)⟩

end Goldbach19.FourierTransfer
