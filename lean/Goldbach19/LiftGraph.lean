import Goldbach19.LiftGraphBudget
import Goldbach19.LiftGraphCost
import Goldbach19.LiftGraphDensity
import Goldbach19.LiftGraphMass
import Goldbach19.LiftGraphSupport
import Goldbach19.TablePowerScales

/-! # From the retained prime table to one graph with many rich paths

The same label pair supplies the degree, the joint vertex-to-degree ratio,
and all the selected paths. The density loss is chosen only after trimming.
-/

namespace Goldbach19.LiftGraph

open EndpointPowers Finset Sample

set_option maxRecDepth 16384
set_option maxHeartbeats 800000

variable {Q W P B : ℝ} {X M S : ℕ} {J : Finset ℕ} {I : Finset (ℕ × ℕ)}
  {t : AddCircle (1 : ℝ)}

/-- Select on the actual support of the loads, using the positive analytic
upper bound `T` for the sum of the spectral costs. -/
private theorem select_retained (hM : 0 < M) (hS : 0 < S) (hMS : M < S^6)
    (hB : 0 < B) (hQ : 0 < Q) (hP : 0 ≤ P) (hBM : B ≤ (M:ℝ))
    (hJ : 0 < (J.card:ℝ)) (hPS : P*S/Q ≤ S)
    (h : TablePower.Retained J S M (bin X M t) (P*S/Q) W I)
    (ht : TwoCells I (bin X M t)) :
    let V := energy I (bin X M t) M
    let R := V^3 / (8*(J.card:ℝ)^2*S)
    let T := 2^28 * (S:ℝ)^3 * V * ((P/Q)^2 + V/(B*S))
    let D₀ := R^2 / (4*S*T*V)
    24 * (2^20*(S:ℝ)^2*J.card/W) * S ≤ D₀ →
      ∃ st ∈ band S ×ˢ band S, st.1 ≠ st.2 ∧ 0 < order J I (bin X M t) st ∧
        D₀ * (1 + S * Real.sqrt (order J I (bin X M t) st / V)) ≤
          degree J (band S) (range M) I (bin X M t) st ∧
        ∃ R : Finset ContactPath, Rich J (band S) (range M) I (bin X M t) st R := by
  intro V R T D₀ hlarge
  have hv : 0 < V := h.pos
  have hR : 0 < R := by unfold R; positivity
  have hT : 0 < T := by unfold T; positivity
  have hu := fejer_total (I := I) (g := bin X M t) (V := V)
    hM hS hMS hB hQ hP hBM (fun y _ => h.cells y) rfl
  have hm := retained_mass h (by positivity) hPS hS hJ
  have hA : ((band S).card:ℝ) ≤ S := Nat.cast_le.mpr (card_band_le S)
  have hg : ∀ w ∈ I, bin X M t w ∈ range M := fun w hw => mem_range.mpr (h.valid w hw)
  exact select_fixed hA hg ht (zero_le_one.trans h.one_le_mu) (fun y _ s _ => h.tags y s)
    (Nat.cast_pos.mpr hS) hT hv hR rfl (fun s _ => specCost_nonneg _ _ _ s) hu
    (fun _ hst => support_pair hM hS hst) hm hlarge

/-- Joint conclusion for the fine grid. No spectral, moment, graph or path
bound is assumed beyond the retained table and its two-cell uniqueness. -/
theorem retained_graph (p : Params) (hQ : 1 < Q) (hgap : 2^629 < Q^p.gap)
    (hX : Q^2 = 4*(X:ℝ)) (hS : (S:ℝ) = Q^p.a) (hN : (J.card:ℝ) = Q^(p.ν-p.u))
    (hP : 0 ≤ P) (hPQ : P ≤ Q) (hM : M = ⌈1024*(4*(X:ℝ)/S)⌉₊)
    (hW : 2^227*(J.card:ℝ)*S^2*Q^(-p.u) ≤ W)
    (h : TablePower.Retained J S M (bin X M t) (P*S/Q) W I)
    (ht : TwoCells I (bin X M t)) :
    ∃ (r : Params) (st : ℕ × ℕ) (R : Finset ContactPath),
      r.u = p.u ∧ r.w = p.w ∧ r.d = p.d ∧ r.e₀ = r.u-r.σ ∧ r.π₀ = 0 ∧ r.ξ = 0 ∧
      st ∈ band S ×ˢ band S ∧ st.1 ≠ st.2 ∧ Rich J (band S) (range M) I (bin X M t) st R ∧
      Budget r Q (4*(X:ℝ)/S) S (order J I (bin X M t) st)
        (degree J (band S) (range M) I (bin X M t) st) := by
  let B := 4*(X:ℝ)/S
  have hq := zero_lt_one.trans hQ
  have hJ : 0 < (J.card:ℝ) := hN.symm ▸ Real.rpow_pos_of_pos hq _
  have hs : 0 < S := Nat.cast_pos.mp (hS.symm ▸ Real.rpow_pos_of_pos hq _)
  have hB : B = Q^2/S := by rw [hX]
  have hBp := TablePower.B_eq_rpow p hQ hS hB
  have hb : 0 < B := hBp.symm ▸ Real.rpow_pos_of_pos hq _
  have hBM : B ≤ (M:ℝ) := (le_mul_of_one_le_left hb.le (by norm_num : (1:ℝ) ≤ 1024)).trans
    (TablePower.grid_lower hM)
  have hm : 0 < M := Nat.cast_pos.mp (hb.trans_le hBM)
  have hMS : M < S^6 := by
    exact_mod_cast (TablePower.grid_le_Q_sq p hQ hgap hS hB hM).trans_lt
      (TablePower.Q_sq_lt_S_sixth p hQ hgap hS)
  obtain ⟨r, hu, hw, hd, he, hpi, hxi, hr, hμ, hF⟩ :=
    retained_density p h hQ hN hS hBp hP hPQ hW
  have hsr : (S:ℝ) = Q^r.a := by simpa only [Params.a, hd] using hS
  have hbr : B = Q^r.b := by simpa only [Params.b, Params.a, hd] using hBp
  have hnr : (J.card:ℝ) = Q^(r.ν-r.u) := by simpa only [Params.ν, hw, hu] using hN
  have hgr : 2^629 < Q^r.gap := by simpa only [Params.gap, hu, hw] using hgap
  have hfp : 0 < (P/Q)^2 + energy I (bin X M t) M / (B*S) :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (div_pos h.pos (by positivity))
  rw [← hu] at hμ
  obtain ⟨hlarge, hbudget⟩ := budget_of_weight r he hpi hxi hQ hgr hnr hsr hbr
    h.pos hfp hr hμ hF
  obtain ⟨st, hst, hne, hv, hD, R, hR⟩ := select_retained hm hs hMS hb hq hP hBM hJ
    (TablePower.PS_div_Q_le_S p hQ hS hPQ) h ht hlarge
  exact ⟨r, st, R, hu, hw, hd, he, hpi, hxi, hst, hne, hR, hbudget hv hD⟩

#print axioms retained_graph

end Goldbach19.LiftGraph
