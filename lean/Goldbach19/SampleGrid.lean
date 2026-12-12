import Goldbach19.GridAbel
import Goldbach19.WeightedGrid

/-! # Summation over a separated sample for every residue -/

namespace Goldbach19.Additive

open Damped AddCircle Finset MeasureTheory

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Y R : ℝ} {q : ℕ} [NeZero q]

noncomputable def weightedTerm (Y : ℝ) (q a : ℕ) [NeZero q] (z : AddCircle (1:ℝ)) : ℝ :=
  ‖residual Y q a z‖^2 / (1 + Y*‖z‖)

theorem weighted_integrable (hY : 4 ≤ Y) (a : ℕ) :
    Integrable (weightedTerm Y q a) haarAddCircle := by
  have hy : 0 < Y := by linarith
  have hc : Continuous (weightedTerm Y q a) := by
    apply ((residual_continuous (show 1 ≤ Y by linarith) q a).norm.pow 2).div
      (continuous_const.add (continuous_const.mul continuous_norm))
    intro z
    exact ne_of_gt (show 0 < 1 + Y*‖z‖ by positivity)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem sum_deviations (hY : 4 ≤ Y) (hr : 0 ≤ R) (a : ℕ) (s : Finset ℕ)
    (x : ℕ → AddCircle (1:ℝ)) (hs : ∀ j ∈ s, ‖x j‖ ≤ R)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/Y ≤ dist (x i) (x j)) :
    ∑ j ∈ s, (∫ z, deviationEnergy Y q a (x j) z ∂haarAddCircle) ≤
      64 * Y^2 * (1 + Y*R) * Real.log (3*Y) *
        ∫ z, weightedTerm Y q a z ∂haarAddCircle := by
  have hy : 0 < Y := by linarith
  let L := 64 * Y^2 * (1 + Y*R) * Real.log (3*Y)
  have hf (j : ℕ) (_ : j ∈ s) : Integrable (deviationEnergy Y q a (x j)) haarAddCircle := by
    have hc : Continuous (deviationEnergy Y q a (x j)) :=
      ((residual_continuous (show 1 ≤ Y by linarith) q a).norm.pow 2).mul
        (((continuous_geom hy).comp (continuous_id.sub continuous_const)).norm.pow 2)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum _ hf, ← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ hf) ((weighted_integrable hY a).const_mul L)
  intro z
  change ∑ j ∈ s, deviationEnergy Y q a (x j) z ≤ L * weightedTerm Y q a z
  unfold deviationEnergy weightedTerm
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (geometric_sum hY hr hs hsep z) (sq_nonneg _)).trans_eq
  unfold L
  ring

theorem sample_grid (hg : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (Y R : ℝ), 4 ≤ Y → (q:ℝ) ≤ Y → 0 ≤ R →
      ∀ (s : ℕ → Finset ℕ) (x : ℕ → ℕ → AddCircle (1:ℝ)),
      (∀ a ∈ range q, ∀ j ∈ s a, ‖x a j‖ ≤ R) →
      (∀ a ∈ range q, ∀ i ∈ s a, ∀ j ∈ s a, i ≠ j → 1/Y ≤ dist (x a i) (x a j)) →
      (∑ a ∈ range q, ∑ j ∈ s a, ∫ z, deviationEnergy Y q a (x a j) z ∂haarAddCircle) ≤
        C * q * Y^2 * (1 + Y*R) * Real.log (3*Y)^4 := by
  obtain ⟨C,hC,h⟩ := weighted_grid hg
  refine ⟨64*C, by positivity, ?_⟩
  intro q hq Y R hY hqY hr s x hs hd
  have hl : 0 < Real.log (3*Y) := by linarith [log_ge_one hY]
  have hy : 0 < Y := by linarith
  apply (sum_le_sum (s := range q) fun a ha =>
    sum_deviations (q := q) hY hr a (s a) (x a) (hs a ha) (hd a ha)).trans
  have hi (a : ℕ) (_ : a ∈ range q) : Integrable (weightedTerm Y q a) haarAddCircle :=
    weighted_integrable hY a
  rw [← mul_sum, ← integral_finsetSum _ hi]
  simp only [weightedTerm, ← sum_div]
  apply (mul_le_mul_of_nonneg_left (h q Y hY hqY) (by positivity :
    0 ≤ 64 * Y^2 * (1 + Y*R) * Real.log (3*Y))).trans_eq
  ring

end Goldbach19.Additive
