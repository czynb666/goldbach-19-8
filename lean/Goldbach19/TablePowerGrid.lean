import Goldbach19.SampleTag
import Goldbach19.SampleTwoCells
import Goldbach19.TablePowerScales
import Goldbach19.TablePowerSample

/-! # The numerical inputs at the translated sample grid -/

namespace Goldbach19.TablePower

open EndpointPowers Finset ArcChoice Sample

variable (p : Params) {Q P V W τ L : ℝ} {X S K : ℕ} {J : Finset ℕ}
  {ψ : ℝ → ℝ} {δ : ℝ} {t : AddCircle (1:ℝ)}

/-- Use the same height normalization for the two folding estimates. -/
theorem folding_scales (hQ : 0 < Q) (hτ : 0 < τ) (hv : V^2/(4*τ) = Q^(3-2*p.v)) :
    2*τ*Q^3/V^2 = Q^(2*p.v)/2 ∧ 4*τ*Q^2/V^2 = Q^(-p.g) := by
  have ht : 0 < Q^(3-2*p.v) := Real.rpow_pos_of_pos hQ _
  have he := (div_eq_iff (show 4*τ ≠ 0 by positivity)).mp hv
  rw [he]
  have h₃ : Q^(2*p.v) * Q^(3-2*p.v) = Q^3 := by
    rw [← Real.rpow_add hQ, show 2*p.v + (3-2*p.v) = ↑(3:ℕ) by push_cast; ring,
      Real.rpow_natCast]
  have h₂ : Q^(-p.g) * Q^(3-2*p.v) = Q^2 := by
    rw [← Real.rpow_add hQ, show -p.g + (3-2*p.v) = 2 by linarith only [p.scales.2.1],
      Real.rpow_two]
  constructor
  · rw [← h₃]; field_simp; norm_num
  · rw [← h₂]; field_simp

set_option maxRecDepth 16384

/-- Real scale comparisons cast to the integer grid and band used by the kernels. -/
theorem grid_inputs (hQ : 1 < Q) (hgap : (2:ℝ)^629 < Q^p.gap)
    (hX : Q^2 = 4*(X:ℝ)) (hS : (S:ℝ) = Q^p.a) (hN : (J.card:ℝ) = Q^(p.ν-p.u))
    (hK : K = ⌈1024 * (4*(X:ℝ)/S)⌉₊) :
    (J.card:ℝ) ≤ 4*(X:ℝ)/S ∧ 16 ≤ 4*(X:ℝ)/S ∧ 4*(X:ℝ)/S ≤ K ∧
    4*S < K ∧ K ≤ 4*X ∧ 4*X < S^6 := by
  have hB : 4*(X:ℝ)/S = Q^2/S := by rw [hX]
  have hs := S_lower p hQ hgap hS
  have hb := mul_128_S_le_B p hQ hgap hS hB
  have hk := grid_lower hK
  refine ⟨N_le_B p hQ hS hN hB, by linarith only [hs, hb],
    by linarith only [hs, hb, hk], ?_, ?_, ?_⟩
  · exact_mod_cast (show 4*(S:ℝ) < K by linarith only [hs, hb, hk])
  · exact_mod_cast (grid_le_Q_sq p hQ hgap hS hB hK).trans_eq hX
  · exact_mod_cast hX.symm.trans_lt (Q_sq_lt_S_sixth p hQ hgap hS)

/-- On the fine grid only the initial energy and the cell packing estimate
remain as inputs from the sample. The tagged estimate is applied before pruning. -/
theorem exists_retained_grid (hx : 0 < X) (hb : Block ψ X δ t J V P)
    (hQ : 1 < Q) (hgap : (2:ℝ)^629 < Q^p.gap) (hX : Q^2 = 4*(X:ℝ))
    (hS : (S:ℝ) = Q^p.a) (hN : (J.card:ℝ) = Q^(p.ν-p.u))
    (hPQ : P ≤ Q) (hK : K = ⌈1024 * (4*(X:ℝ)/S)⌉₊) (hL : L ≤ Q^(2*p.v))
    (hW : 2^227*(J.card:ℝ)*S^2*Q^(-p.u) ≤ W)
    (h11 : W ≤ energy (table J S) (bin X K t) K)
    (h15 : ∀ D ⊆ table J S, energy D (bin X K t) K ≤
      42*(P*S/Q)*D.card + 46*(S:ℝ)*J.card*L) :
    ∃ I, Retained J S K (bin X K t) (P*S/Q) W I ∧ LiftGraph.TwoCells I (bin X K t) := by
  obtain ⟨hn, h16, hk, h4, _, hy⟩ := grid_inputs p hQ hgap hX hS hN hK
  have hkp : 0 < K := (Nat.zero_le _).trans_lt h4
  have hp := zero_lt_one.trans_le hb.2.2.1
  have hq := zero_lt_one.trans hQ
  obtain ⟨I, hi⟩ := exists_retained p hQ.le hS hN hL (by positivity : 0 ≤ P*S/Q)
    (PS_div_Q_le_S p hQ hS hPQ) (fun w _ => cell_lt hkp (Collision.orbitLabel X t w))
    hW h11 h15 (tagEnergy_le (Subset.refl _) hb.1 hn h16 hk hy)
  exact ⟨I, hi, two_cells hx hb hi.sub hk h4⟩

end Goldbach19.TablePower
