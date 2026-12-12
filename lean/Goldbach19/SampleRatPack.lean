import Goldbach19.SampleRatArc
import Goldbach19.SamplePackGrid

/-! # The uniform packing bound (15) on the critical sample table -/

namespace Goldbach19.Sample

open ArcChoice Finset

variable {X K S : ℕ} {t : AddCircle (1:ℝ)} {J : Finset ℕ}
  {ψ : ℝ → ℝ} {δ V P : ℝ}

/-- All image counts and collision properties have been discharged on the
full table, so the energy bound applies to every subtable used in pruning. -/
theorem energy_pack_table (hx : 0 < X) (hb : Block ψ X δ t J V P)
    (hc : Critical X δ t J V P) (hP : 4*(S:ℝ)^2 < P) (hK : 4*(X:ℝ)/S ≤ K)
    (hY : 4*X < S^6) (hS : 20 < S) :
    ∀ I ⊆ table J S, energy I (bin X K t) K ≤
      42*(P*S/Real.sqrt (4*(X:ℝ)))*I.card +
        46*(S:ℝ)*J.card*(2*(X:ℝ)^(δ/4)*Real.sqrt (4*(X:ℝ))^3/V^2) :=
  energy_pack_grid hx hb hc hP hK hY
    (fun y _ => rat_nondiv_images hx hb hP hK hY y)
    (fun y _ => rat_div_image hx hb hS hK (hc.height_count hx hb).1 y)

end Goldbach19.Sample
