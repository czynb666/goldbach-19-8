import Goldbach19.TrimJoinUniform

/-! # Pruning the actual sample at the normalized finite scales -/

namespace Goldbach19.TrimJoin

open EndpointPowers Sample Finset Boxes ArcChoice

set_option maxRecDepth 16384

variable {p : Params} {Q V P δ W : ℝ} {X S K : ℕ} {J : Finset ℕ}
  {ψ : ℝ → ℝ} {t : AddCircle (1:ℝ)}

/-- Both deletions use the same lower bound `W`. Uniqueness holds on the
actual retained records, with the original translate and the fine grid. -/
theorem retained_of_le (h : FiniteScales p Q S J.card (normalized X δ V) P)
    (hx : 0 < X) (hb : Block ψ X δ t J V P) (hc : Critical X δ t J V P)
    (hQ : Q = Real.sqrt (4*(X:ℝ))) (hK : K = ⌈1024*(4*(X:ℝ)/S)⌉₊)
    (hW : 2^227*(J.card:ℝ)*S^2*Q^(-p.u) ≤ W)
    (hfull : W ≤ energy (table J S) (bin X K t) K) :
    ∃ I, TablePower.Retained J S K (bin X K t) (P*S/Q) W I ∧
      LiftGraph.TwoCells I (bin X K t) := by
  have hX : Q^2 = 4*(X:ℝ) := by rw [hQ, Real.sq_sqrt (by positivity)]
  obtain ⟨_, _, hk, hlarge, _, _⟩ := TablePower.grid_inputs p h.base h.gap hX h.width h.count hK
  have hpos : 0 < K := (Nat.zero_le _).trans_lt hlarge
  have hq := zero_lt_one.trans h.base
  have hp := zero_lt_one.trans_le hb.2.2.1
  have hL : Q^(2*p.v)/2 ≤ Q^(2*p.v) := half_le_self (Real.rpow_pos_of_pos hq _).le
  have hu := uniform h hx hb hc hQ hK
  obtain ⟨I, hi⟩ := TablePower.exists_retained p h.base.le h.width h.count hL
    (by positivity : 0 ≤ P*S/Q) (TablePower.PS_div_Q_le_S p h.base h.width h.upper)
    (fun w _ => cell_lt hpos (Collision.orbitLabel X t w)) hW hfull
    (fun D hD => (hu D hD).1) (hu _ (Subset.refl _)).2
  exact ⟨I, hi, two_cells hx hb hi.sub hk hlarge⟩

/-- In particular, at least half of the full sample energy survives. -/
theorem retained (h : FiniteScales p Q S J.card (normalized X δ V) P)
    (hx : 0 < X) (hb : Block ψ X δ t J V P) (hc : Critical X δ t J V P)
    (hQ : Q = Real.sqrt (4*(X:ℝ))) (hK : K = ⌈1024*(4*(X:ℝ)/S)⌉₊)
    (hW : 2^227*(J.card:ℝ)*S^2*Q^(-p.u) ≤ energy (table J S) (bin X K t) K) :
    ∃ I, TablePower.Retained J S K (bin X K t) (P*S/Q)
      (energy (table J S) (bin X K t) K) I ∧ LiftGraph.TwoCells I (bin X K t) :=
  retained_of_le h hx hb hc hQ hK hW le_rfl

#print axioms retained

end Goldbach19.TrimJoin
