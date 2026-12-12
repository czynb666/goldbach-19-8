import Goldbach19.LiftGraphScale
import Goldbach19.TablePowerSample

/-! # Density parameters from the retained fine-grid table -/

namespace Goldbach19.LiftGraph

open EndpointPowers

/-- Choose the graph density after pruning, keeping the original physical scales. -/
theorem retained_density (p : Params) {Q P B W : ℝ} {J : Finset ℕ} {S K : ℕ}
    {g : ℕ × ℕ → ℕ} {I : Finset (ℕ × ℕ)}
    (h : TablePower.Retained J S K g (P*S/Q) W I) (hQ : 1 < Q)
    (hN : (J.card:ℝ) = Q^(p.ν-p.u)) (hS : (S:ℝ) = Q^p.a) (hB : B = Q^p.b)
    (hP : 0 ≤ P) (hPQ : P ≤ Q) (hW : 2^227*(J.card:ℝ)*S^2*Q^(-p.u) ≤ W) :
    let V := Sample.energy I g K
    ∃ r : Params, r.u = p.u ∧ r.w = p.w ∧ r.d = p.d ∧
      r.e₀ = r.u-r.σ ∧ r.π₀ = 0 ∧ r.ξ = 0 ∧ (J.card:ℝ)*S^2/V ≤ Q^r.σ ∧
      2^20*(S:ℝ)^2*J.card/W ≤ Q^p.u/2^49 ∧ (P/Q)^2 + V/(B*S) ≤ 2^8*Q^r.lam := by
  intro V
  let M := (J.card:ℝ)*S^2
  let Rc := M / V
  have hM : 0 < M := by
    have hq := zero_lt_one.trans hQ
    unfold M
    rw [hN, hS]
    positivity
  have hbase : 2^227 * Q^(0-p.u) ≤ W / M := by
    rw [zero_sub, le_div_iff₀ hM, mul_right_comm]
    unfold M
    rw [← mul_assoc ((2:ℝ)^227)]
    exact hW
  obtain ⟨hv, hlo, _, hσ, _, hμ⟩ := pruned_scales (k := 207) (c := 0) (Rc := Rc)
    (μ := 2^20*(S:ℝ)^2*J.card/W) hQ p.hu le_rfl (by decide) hM hbase h.keep h.cap rfl
    (by unfold M; ring)
  let σ := max 0 (Real.logb Q Rc)
  have hs : 0 ≤ σ := le_max_left _ _
  let r : Params := { p with
    σ := σ
    e₀ := p.u - σ
    π₀ := 0
    ξ := 0
    slo := hs
    shi := hσ
    elo := sub_nonneg.mpr hσ
    ehi := sub_le_sub_left hs _
    plo := le_rfl
    phi := hs
    xlo := le_rfl }
  obtain ⟨hr, hrec⟩ := density_powers (σ := σ) hQ hlo rfl
  exact ⟨r, rfl, rfl, rfl, rfl, rfl, rfl, hr, hμ,
    fejer_scale r (Rc := Rc) hQ hP hPQ hv hN hS hB rfl hrec⟩

end Goldbach19.LiftGraph

#print axioms Goldbach19.LiftGraph.retained_density
