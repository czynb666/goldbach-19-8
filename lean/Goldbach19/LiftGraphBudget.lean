import Goldbach19.LiftGraphScale

/-! # Joint budget and path scales of the same graph -/

namespace Goldbach19.LiftGraph

open EndpointPowers

/-- `v` is the vertex count in the selected graph; `D` its average outdegree.
The single threshold `D^2/(4*v)` controls all retained endpoint pairs. -/
structure Budget (p : Params) (Q B S v D : ℝ) : Prop where
  vpos : 0 < v
  dpos : 0 < D
  lower : Q^(2*p.a-p.H) / 2^44 ≤ D
  joint : S^4 * v / D^2 ≤ 2^88 * Q^p.zStar
  zbound : S^4 / (D^2 / (4*v)) ≤ 2^90 * Q^p.zStar
  fbound : 2^22 * (S^4 / (D^2 / (4*v))) ≤ 2^112 * Q^p.zStar
  many : 2^28 < D^2 / (4*v)
  narrow : 256 * (2^22 * (S^4 / (D^2 / (4*v)))) < min B (S^4)

theorem Budget.rich {p : Params} {Q B S v D : ℝ} (h : Budget p Q B S v D) :
    76896 ≤ D^2 / (4*v) := le_trans (by norm_num : (76896:ℝ) ≤ 2^28) h.many.le

set_option maxRecDepth 16384 in
/-- The cost upper bound can replace the actual sum of spectral costs. This
also avoids having to separately prove the latter is strictly positive. -/
theorem budget_of_weight (p : Params) {Q N S V B F μ : ℝ}
    (he : p.e₀ = p.u - p.σ) (hpi : p.π₀ = 0) (hxi : p.ξ = 0)
    (hQ : 1 < Q) (hgap : 2^629 < Q^p.gap) (hN : N = Q^(p.ν-p.u))
    (hS : S = Q^p.a) (hB : B = Q^p.b) (hV : 0 < V) (hFp : 0 < F)
    (hR : N*S^2/V ≤ Q^p.σ) (hμ : μ ≤ Q^p.u / 2^49) (hF : F ≤ 2^8 * Q^p.lam) :
    let R := V^3 / (8*N^2*S)
    let T := 2^28 * S^3 * V * F
    let D₀ := R^2 / (4*S*T*V)
    24*μ*S ≤ D₀ ∧ ∀ {v D : ℝ}, 0 < v → D₀ * (1 + S * Real.sqrt (v/V)) ≤ D →
      Budget p Q B S v D := by
  intro R T D₀
  have hs : 0 < S := hS.symm ▸ Real.rpow_pos_of_pos (zero_lt_one.trans hQ) _
  have ht : 0 < T := by unfold T; positivity
  obtain ⟨hl, hd, hjoint⟩ := graph_scales p (R := R) (Dstar := D₀) he hpi hxi
    hQ.le hN hS hV ht rfl hR hμ hF le_rfl rfl rfl
  refine ⟨hl, ?_⟩
  intro v D hv hD
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hjoint hv.le hD
  have hlarge : 2^120 < Q^(1/12:ℝ) := by
    have hg : p.gap ≤ 1/12 := by unfold Params.gap; linarith only [p.hu, p.hw]
    exact ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 120 ≤ 629)).trans_lt
      hgap).trans_le (Real.rpow_le_rpow_of_exponent_le hQ.le hg)
  obtain ⟨hz, hf, _, _, hk, hsm⟩ := path_scales p hQ hlarge hS hB hv h₂
    (h₃.trans h₄) rfl rfl rfl
  exact ⟨hv, h₂, hd.trans h₁, h₃.trans h₄, hz, hf, hk, hsm⟩

end Goldbach19.LiftGraph
