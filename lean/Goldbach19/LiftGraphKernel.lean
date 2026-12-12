import Goldbach19.SampleTable
import Goldbach19.SampleTagKernel

/-! # Weighted fine-cell spectral costs for graph selection -/

namespace Goldbach19.LiftGraph

open AddCircle Sample Finset

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def spanLen (K S : ℕ) : ℕ := ⌈((K:ℝ) / (4*S)) / 16⌉₊

/-- A signed difference of two short frequencies. -/
noncomputable def wave (K : ℕ) (w : ℕ → ℝ) (s : ℕ) (a : ℕ × ℕ) : ℂ :=
  ∑ i ∈ range K, (w i : ℂ) * fourier ((a.1:ℤ) - a.2) (s • center K i)

noncomputable def specCost (K L : ℕ) (w : ℕ → ℝ) (s : ℕ) : ℝ :=
  (4 / (L:ℝ)^2) * ∑ a ∈ range L ×ˢ range L, ‖wave K w s a‖^2

theorem specCost_nonneg (K L : ℕ) (w : ℕ → ℝ) (s : ℕ) : 0 ≤ specCost K L w s :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

end Goldbach19.LiftGraph
