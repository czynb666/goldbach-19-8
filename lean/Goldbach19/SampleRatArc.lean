import Goldbach19.SampleRatGrid
import Goldbach19.SampleArc
import Goldbach19.SamplePack

/-! # How many reduced rational images can meet one sample cell? -/

namespace Goldbach19.Sample

open AddCircle Finset Collision ArcChoice ExtendedModel
open scoped Classical

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {X K S : ℕ} {t : AddCircle (1:ℝ)} {J : Finset ℕ}
  {ψ : ℝ → ℝ} {δ V P D : ℝ} {w : ℕ × ℕ}

theorem ratImage_radius (hx : 0 < X) (hb : Block ψ X δ t J V P)
    (hK : 4*(X:ℝ)/S ≤ K) (hw : w ∈ table J S) :
    ‖ratImage (ratDen X t) (ratNum X t) w - center K (bin X K t w)‖ ≤
      5*(S:ℝ)/(2*P*Real.sqrt (4*(X:ℝ))) := by
  obtain ⟨hi,hp⟩ := mem_product.mp hw
  have hu := (mem_Ico.mp (mem_filter.mp hp).1).2
  have hs : 0 < S := by omega
  have hs' : 0 < (S:ℝ) := by positivity
  have hk : 0 < K := Nat.cast_pos.mp ((by positivity : 0 < 4*(X:ℝ)/S).trans_le hK)
  have hp' : 0 < P := zero_lt_one.trans_le hb.2.2.1
  have hQ : P ≤ Real.sqrt (4*(X:ℝ)) :=
    (ratDen_bounds hb hi).1.trans ((Nat.cast_le.mpr (rat_pick_spec hx t w.1).2.1).trans
      (Nat.floor_le (Real.sqrt_nonneg _)))
  have hscale : P * Real.sqrt (4*(X:ℝ)) ≤ (K:ℝ) * S := by
    apply (mul_le_mul_of_nonneg_right hQ (Real.sqrt_nonneg _)).trans
    rw [Real.mul_self_sqrt (by positivity)]
    exact (div_le_iff₀ hs').mp hK
  have hcell : 1/(2*(K:ℝ)) ≤ (S:ℝ)/(2*P*Real.sqrt (4*(X:ℝ))) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hscale]
  have hpt : ‖ratImage (ratDen X t) (ratNum X t) w - orbitLabel X t w‖ ≤
      2*(S:ℝ) * (1/(P*Real.sqrt (4*(X:ℝ)))) := by
    rw [norm_sub_rev, orbitLabel, ratImage, ← smul_sub]
    apply norm_nsmul_le.trans
    exact mul_le_mul (by exact_mod_cast hu.le) (ratPoint_pick_dist hx hb hi)
      (norm_nonneg _) (by positivity)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (orbitLabel X t w) _).trans
  exact (add_le_add hpt ((center_close hk _).trans hcell)).trans_eq (by ring)

theorem ratImage_card {I : Finset (ℕ × ℕ)} (hx : 0 < X) (hb : Block ψ X δ t J V P)
    (hK : 4*(X:ℝ)/S ≤ K) (hI : I ⊆ table J S) (hD : 0 < D)
    (hd : ∀ w ∈ I, 0 < addOrderOf (ratImage (ratDen X t) (ratNum X t) w) ∧
      (addOrderOf (ratImage (ratDen X t) (ratNum X t) w) : ℝ) ≤ D) (a : ℕ) :
    (((I.filter fun w => bin X K t w = a).image (ratImage (ratDen X t) (ratNum X t))).card : ℝ) ≤
      1 + 2 * (5*(S:ℝ)/(2*P*Real.sqrt (4*(X:ℝ)))) * D^2 := by
  have hp : 0 < P := zero_lt_one.trans_le hb.2.2.1
  apply arc_count _ (center K a) hD (by positivity)
  intro x h
  obtain ⟨w,hw,rfl⟩ := mem_image.mp h
  obtain ⟨hi,ha⟩ := mem_filter.mp hw
  rw [← ha]
  exact ⟨(hd w hi).1, (hd w hi).2, ratImage_radius hx hb hK (hI hi)⟩

/-- The nondividing image has order `q < 2P`. -/
theorem rat_nondiv_images (hx : 0 < X) (hb : Block ψ X δ t J V P)
    (hP : 4*(S:ℝ)^2 < P) (hK : 4*(X:ℝ)/S ≤ K) (hY : 4*X < S^6) (a : ℕ) :
    ((((nondivRows (table J S) (ratDen X t)).filter fun w => bin X K t w = a).image
      (ratImage (ratDen X t) (ratNum X t))).card : ℝ) ≤ 21*(P*S/Real.sqrt (4*(X:ℝ))) := by
  have hp : 0 < P := zero_lt_one.trans_le hb.2.2.1
  have hs : 0 < S := Nat.pos_of_ne_zero fun h => by simp [h] at hY
  have hQ : Real.sqrt (4*(X:ℝ)) < (S:ℝ)^3 := by
    rw [Real.sqrt_lt' (by positivity), ← pow_mul]
    exact_mod_cast hY
  have hT : 1 ≤ P*S/Real.sqrt (4*(X:ℝ)) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    apply hQ.le.trans
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (S:ℝ)]) (Nat.cast_nonneg _)
  refine (ratImage_card (D := 2*P) hx hb hK (filter_subset _ _) (by positivity) ?_ a).trans ?_
  · intro w hw
    obtain ⟨hw,hd⟩ := mem_filter.mp hw
    obtain ⟨hi,hw⟩ := mem_product.mp hw
    obtain ⟨hq,_,_,hc⟩ := rat_pick_spec hx t w.1
    rw [ratImage_order_of_not_dvd hq hc (mem_filter.mp hw).2 hd]
    exact ⟨hq, (ratDen_bounds hb hi).2.le⟩
  calc
    _ = 1 + 20*(P*S/Real.sqrt (4*(X:ℝ))) := by field_simp; ring
    _ ≤ _ := by linarith only [hT]

/-- The dividing image has order `q/p < 2P/S`. The resulting integral
cardinality bound is strict at two once `S > 20`. -/
theorem rat_div_image (hx : 0 < X) (hb : Block ψ X δ t J V P)
    (hS : 20 < S) (hK : 4*(X:ℝ)/S ≤ K) (hPQ : P ≤ Real.sqrt (4*(X:ℝ))) (a : ℕ) :
    (((divRows (table J S) (ratDen X t)).filter fun w => bin X K t w = a).image
      (ratImage (ratDen X t) (ratNum X t))).card ≤ 1 := by
  have hp : 0 < P := zero_lt_one.trans_le hb.2.2.1
  have hs : 0 < S := by omega
  apply Nat.le_of_lt_succ
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_succ, Nat.cast_one]
  refine (ratImage_card (D := 2*P/S) hx hb hK (filter_subset _ _) (by positivity) ?_ a).trans_lt ?_
  · intro w hw
    obtain ⟨hw,hd⟩ := mem_filter.mp hw
    obtain ⟨hi,hw⟩ := mem_product.mp hw
    obtain ⟨hu,hw⟩ := mem_filter.mp hw
    obtain ⟨hq,_,_,hc⟩ := rat_pick_spec hx t w.1
    rw [ratImage_order_of_dvd hq hc hw.pos hd]
    refine ⟨Nat.div_pos (Nat.le_of_dvd hq hd) hw.pos, ?_⟩
    rw [Nat.cast_div hd (by exact_mod_cast hw.ne_zero : (w.2:ℝ) ≠ 0)]
    exact div_le_div₀ (by positivity) (ratDen_bounds hb hi).2.le (by positivity)
      (Nat.cast_le.mpr (mem_Ico.mp hu).1)
  calc
    _ = 1 + 20*P/(S*Real.sqrt (4*(X:ℝ))) := by field_simp; ring
    _ < 1 + 1 := by
      have ht : 20*P < S*Real.sqrt (4*(X:ℝ)) :=
        (mul_lt_mul_of_pos_right (by exact_mod_cast hS : (20:ℝ) < S) hp).trans_le
          (mul_le_mul_of_nonneg_left hPQ (Nat.cast_nonneg _))
      exact add_lt_add_right ((div_lt_one (by positivity)).mpr ht) _

end Goldbach19.Sample
