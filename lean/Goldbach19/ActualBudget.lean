import Goldbach19.ActualScales
import Goldbach19.ActualSystem
import Goldbach19.LiftGraphBudget

/-! # Transfer of the joint budget to the actual selected system -/

namespace Goldbach19.Actual

open EndpointPowers Finset LiftGraph Sample

variable {X S M : ℕ} {ψ : ℝ → ℝ} {δ V P Q : ℝ} {t : AddCircle (1 : ℝ)}
  {J : Finset ℕ} {I : Finset (ℕ × ℕ)} {st : ℕ × ℕ} {R : Finset ContactPath} {p : Params}

/-- Keep the original observations and the selected paths. The only
exponent data required here are for the post-trimming parameter `p`. -/
theorem of_budget (hx : 0 < X) (hb : ArcChoice.Block ψ X δ t J V P)
    (hc : ArcChoice.Critical X δ t J V P)
    (hs : FiniteScales p Q S J.card (V ^ 2 / (4 * (X : ℝ) ^ (δ / 4))) P)
    (hX : Q ^ 2 = 4 * (X : ℝ)) (hM : M = ⌈1024 * (4 * (X : ℝ) / S)⌉₊)
    (hI : I ⊆ table J S) (hst : st ∈ band S ×ˢ band S) (hne : st.1 ≠ st.2)
    (hr : LiftGraph.Rich J (band S) (range M) I (bin X M t) st R)
    (hbud : Budget p Q (4 * (X : ℝ) / S) S (order J I (bin X M t) st)
      (degree J (band S) (range M) I (bin X M t) st)) :
    ∃ g : Goldbach19.Rich.System (ℕ × ℕ), g.Selected R ∧ 0 < g.E ∧
      g.S = Q ^ p.a ∧ g.Y = Q ^ 2 ∧ g.G = Q ^ (-p.g) ∧ Q ^ (1 - p.u) ≤ g.H ∧
      Q ^ (2 + p.a) ≤ g.A ∧ Q ^ (2 * p.a - p.H) / 2 ^ 44 ≤ g.D ∧
      g.Z ≤ 2 ^ 90 * Q ^ p.zStar ∧ g.F ≤ 2 ^ 112 * Q ^ p.zStar := by
  obtain ⟨hgrid, hf⟩ := grid_scales hs hX rfl
  obtain ⟨g, hsel, _, _, hS, _, hY, _, hG, hF, hK, hH, hD⟩ :=
    realize hx hb hc hI hgrid hf (TablePower.grid_lower hM) hst hne hr
      rfl rfl hbud.rich hbud.narrow (folding_density hs hX)
  have hS' := hS.trans hs.width
  have hY' := hY.trans hX.symm
  refine ⟨g, hsel, ?_, hS', hY', hG, hs.lower.trans_eq hH.symm, ?_,
    hbud.lower.trans_eq hD.symm, ?_, hF.le.trans hbud.fbound⟩
  · have hd : 0 < g.D := hbud.dpos.trans_eq hD.symm
    by_contra! hE
    exact hd.not_ge (div_nonpos_of_nonpos_of_nonneg hE (Nat.cast_nonneg _))
  · rw [Real.rpow_add (zero_lt_one.trans hs.base), Real.rpow_two, ← hY', ← hS']
    exact g.shift.le
  · rw [Goldbach19.Rich.System.Z, hS, hK]
    exact hbud.zbound

#print axioms of_budget

end Goldbach19.Actual
