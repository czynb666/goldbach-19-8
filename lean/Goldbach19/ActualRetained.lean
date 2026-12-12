import Goldbach19.ActualBudget
import Goldbach19.LiftGraph
import Goldbach19.RichBounds
import Goldbach19.RowPower

/-! # The row inequality for the graph selected from a retained table -/

namespace Goldbach19.Actual

open EndpointPowers Finset LiftGraph Sample

set_option maxRecDepth 16384

variable {X S M : ℕ} {ψ : ℝ → ℝ} {δ V P Q W : ℝ} {t : AddCircle (1 : ℝ)}
  {J : Finset ℕ} {I : Finset (ℕ × ℕ)} {p : Params}

/-- A single application of weighted graph selection suffices. In particular,
`r` is the density-adjusted parameter of this graph, not of another subtable. -/
theorem retained_row (hx : 0 < X) (hb : ArcChoice.Block ψ X δ t J V P)
    (hc : ArcChoice.Critical X δ t J V P)
    (hs : FiniteScales p Q S J.card (V ^ 2 / (4 * (X : ℝ) ^ (δ / 4))) P)
    (hX : Q ^ 2 = 4 * (X : ℝ)) (hM : M = ⌈1024 * (4 * (X : ℝ) / S)⌉₊)
    (hW : 2 ^ 227 * (J.card : ℝ) * S ^ 2 * Q ^ (-p.u) ≤ W)
    (hi : TablePower.Retained J S M (bin X M t) (P * S / Q) W I)
    (ht : TwoCells I (bin X M t)) :
    ∃ r : Params, FiniteScales r Q S J.card (V ^ 2 / (4 * (X : ℝ) ^ (δ / 4))) P ∧
      1 / 8 ≤ 2 ^ 129 * Q ^ (r.rankOne r.zStar (3 * r.a)) + 2 ^ 303 * Q ^ r.sharp := by
  obtain ⟨r, st, R, hu, hw, hd, he, hpi, hxi, hst, hne, hr, hbud⟩ :=
    retained_graph p hs.base hs.gap hX hs.width hs.count (zero_le_one.trans hb.2.2.1)
      hs.upper hM hW hi ht
  have hs' := transfer hs hu hw hd he hpi hxi
  obtain ⟨g, hsel, hE, hS, _, hG, hP, hA, hD, hZ, _⟩ :=
    of_budget hx hb hc hs' hX hM hi.sub hst hne hr hbud
  have hrow := hsel.bounds_of_scale r hs'.base hs'.gap hS hG hP hZ hA hD
  exact ⟨r, hs', RowPower.row_bound r hs'.base hS hG g.zpos hZ g.budget hA hD hE hrow⟩

#print axioms retained_row

end Goldbach19.Actual
