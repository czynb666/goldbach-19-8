import Goldbach19.ModelExtension

/-! # Two remaining moment bounds for the paper's cutoff -/

namespace Goldbach19.ArcChoice

open AddCircle MeasureTheory ExtendedModel

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The two prime-sum estimates left after bounding the extension
and its coefficients. Both are taken for the same choice of arcs. -/
def TwoBounds (ψ : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ A : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let D := discrepancy ψ X (pick (order X))
    let M := localModel ψ X (pick (order X))
    let B := A * (X : ℝ) ^ (19 / 8 + ε)
    (∫ t, ‖D t‖ ^ 4 ∂haarAddCircle) ≤ B ∧
    (∫ t, ‖M t * D t‖ ^ 2 ∂haarAddCircle) ≤ B

theorem bounds_of_two {ψ : ℝ → ℝ} (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    {ε : ℝ} (hε : 0 < ε) (h : TwoBounds ψ ε) : Bounds ψ ε := by
  obtain ⟨A, N, ha⟩ := h
  obtain ⟨K, hK, hk⟩ := extension_integral hε
  refine ⟨max A K, max 1 N, ?_⟩
  intro X hX
  obtain ⟨hx, hn⟩ := max_le_iff.mp hX
  obtain ⟨hf, hi⟩ := ha X hn
  have hb : A * (X : ℝ) ^ (19 / 8 + ε) ≤ max A K * (X : ℝ) ^ (19 / 8 + ε) :=
    mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  refine ⟨hf.trans hb, hi.trans hb, (hk ψ hψ hm X hx).trans ?_⟩
  exact mul_le_mul (le_max_right ..)
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by linarith))
    (by positivity) (hK.le.trans (le_max_right ..))

end Goldbach19.ArcChoice
