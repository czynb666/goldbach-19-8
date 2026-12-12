import Goldbach19.ExcessSlice
import Goldbach19.SampleRatPack
import Goldbach19.TablePowerGrid

/-! # Uniform fine-grid estimates at the normalized height -/

namespace Goldbach19.TrimJoin

open EndpointPowers Sample Finset Boxes ArcChoice

set_option maxRecDepth 16384 in
/-- The packing and tagged second moments (15) and (16) on the same subtable. -/
theorem uniform {p : Params} {Q V P δ : ℝ} {X S K : ℕ} {J : Finset ℕ}
    {ψ : ℝ → ℝ} {t : AddCircle (1:ℝ)}
    (h : FiniteScales p Q S J.card (normalized X δ V) P)
    (hx : 0 < X) (hb : Block ψ X δ t J V P) (hc : Critical X δ t J V P)
    (hQ : Q = Real.sqrt (4*(X:ℝ))) (hK : K = ⌈1024*(4*(X:ℝ)/S)⌉₊) :
    ∀ I ⊆ table J S, energy I (bin X K t) K ≤
      42*(P*S/Q)*I.card + 46*(S:ℝ)*J.card*(Q^(2*p.v)/2) ∧
      tagEnergy I (bin X K t) K S ≤ 1024*(S:ℝ)*J.card := by
  have hX : Q^2 = 4*(X:ℝ) := by rw [hQ, Real.sq_sqrt (by positivity)]
  obtain ⟨hn, hB, hk, _, _, hY⟩ :=
    TablePower.grid_inputs p h.base h.gap hX h.width h.count hK
  have hP := TablePower.four_mul_S_sq_lt_P p h.base h.gap h.width h.lower
  have hS : 20 < S := by
    exact_mod_cast (show (20:ℝ) < 2048 by norm_num).trans_le
      (TablePower.S_lower p h.base h.gap h.width)
  have hv : normalized X δ V = Q^(3-2*p.v) := by
    rw [h.height, show 2+p.g = 3-2*p.v by linarith only [p.scales.2.1]]
  have hτ : 0 < (X:ℝ)^(δ/4) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hx) _
  have hL := (TablePower.folding_scales p (V := V) (zero_lt_one.trans h.base) hτ hv).1
  have h15 := energy_pack_table hx hb hc hP hk hY hS
  rw [← hQ, hL] at h15
  intro I hI
  exact ⟨h15 I hI, tagEnergy_le hI hb.1 hn hB hk hY⟩

end Goldbach19.TrimJoin
