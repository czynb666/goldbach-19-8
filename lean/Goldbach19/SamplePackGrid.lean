import Goldbach19.SampleRatGrid
import Goldbach19.SliceDenominators
import Goldbach19.SamplePack

/-! # Packing on the translated sample grid at critical height -/

namespace Goldbach19.Sample

open ArcChoice ExtendedModel Collision Finset AddCircle
open scoped Classical

variable {X K S : ℕ} {t : AddCircle (1:ℝ)} {J : Finset ℕ}
  {ψ : ℝ → ℝ} {δ V P : ℝ}

/-- Estimate (15) for all subtables, using image counts only on the full table. -/
theorem energy_pack_grid (hx : 0 < X) (hb : Block ψ X δ t J V P)
    (hc : Critical X δ t J V P) (hP : 4*(S:ℝ)^2 < P) (hK : 4*(X:ℝ)/S ≤ K)
    (hY : 4*X < S^6)
    (himages : ∀ y ∈ range K,
      ((((nondivRows (table J S) (ratDen X t)).filter fun w => bin X K t w = y).image
        (ratImage (ratDen X t) (ratNum X t))).card : ℝ) ≤ 21*(P*S/Real.sqrt (4*(X:ℝ))))
    (hone : ∀ y ∈ range K,
      (((divRows (table J S) (ratDen X t)).filter fun w => bin X K t w = y).image
        (ratImage (ratDen X t) (ratNum X t))).card ≤ 1) :
    ∀ I ⊆ table J S, energy I (bin X K t) K ≤
      42*(P*S/Real.sqrt (4*(X:ℝ)))*I.card +
        46*(S:ℝ)*J.card*(2*(X:ℝ)^(δ/4)*Real.sqrt (4*(X:ℝ))^3/V^2) := by
  have hs : 0 < S := Nat.pos_of_ne_zero fun h => by simp [h] at hY
  have hk : 0 < K := Nat.cast_pos.mp ((by positivity : 0 < 4*(X:ℝ)/S).trans_le hK)
  have hp : 0 < P := zero_lt_one.trans_le hb.2.2.1
  have hv : 0 < V := hb.2.1
  have hQ : order X < S^3 := by
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_pow]
    apply (Nat.floor_le (Real.sqrt_nonneg (4*(X:ℝ)))).trans_lt
    rw [Real.sqrt_lt' (by positivity), ← pow_mul]
    exact_mod_cast hY
  let q := ratDen X t
  let r := ratImage q (ratNum X t)
  have hit (a b) (h : PackCollision (table J S) (bin X K t) q r a b) :=
    rat_pick_collision hx hb hP hK (w := a) (z := b)
      (mem_filter.mp h.1).1 (mem_filter.mp h.2.1).1
      (mem_filter.mp h.1).2 (mem_filter.mp h.2.1).2 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  refine energy_pack (g := bin X K t) q r (Subset.refl _)
    (fun w _ => cell_lt hk (orbitLabel X t w)) (by positivity) ?_ (by positivity) ?_
    himages hone ?_ ?_ (fun a b h => (hit a b h).1) ?_
  · rw [div_le_iff₀ (by positivity), mul_comm P]
    exact mul_le_mul_of_nonneg_left (hc.height_count hx hb).1 (Nat.cast_nonneg _)
  · intro i _
    exact (le_div_iff₀ (pow_pos hv 2)).mpr (hc.at_denom hx (q i))
  · intro a ha b hb' he ht
    obtain ⟨ha, hda⟩ := mem_filter.mp ha
    obtain ⟨_, hdb⟩ := mem_filter.mp hb'
    have hprime : a.2.Prime := (mem_filter.mp (mem_product.mp ha).2).2
    obtain ⟨ha0, _, _, hac⟩ := rat_pick_spec hx t a.1
    obtain ⟨hb0, _, _, hbc⟩ := rat_pick_spec hx t b.1
    exact rat_div_den_eq ha0 hac hb0 hbc hprime.pos hda hdb he ht
  · intro i _
    obtain ⟨hi, hi', _⟩ := rat_pick_spec hx t i
    exact rat_band_dvd_card_two hi hi' hQ
  · intro a b c d hab hcd hac hbd
    have hc' := (mem_product.mp (mem_filter.mp hcd.1).1).2
    have hd' := (mem_product.mp (mem_filter.mp hcd.2.1).1).2
    apply (hit a b hab).2.2 c.2 hc' d.2 hd'
    rw [hac, hbd]
    exact hcd.2.2.2.2

end Goldbach19.Sample
