import Goldbach19.SampleRat

/-! # Rational collisions on the translated sample grid

For a fixed prime, cancellation of the reduced rational image puts the
observations on a single short arc. Multiplication does not wrap their
difference, and the strict cell width then gives injectivity.
-/

namespace Goldbach19.Sample

open AddCircle Finset Collision ArcChoice ExtendedModel GoldbachDensityCircle

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

noncomputable def ratDen (X : ℕ) (t : AddCircle (1:ℝ)) (i : ℕ) : ℕ :=
  (pick (order X) (t + sample X i)).1

noncomputable def ratNum (X : ℕ) (t : AddCircle (1:ℝ)) (i : ℕ) : ℕ :=
  (pick (order X) (t + sample X i)).2

variable {X K S i : ℕ} {t : AddCircle (1:ℝ)} {J : Finset ℕ}
  {ψ : ℝ → ℝ} {δ V P : ℝ} {w z : ℕ × ℕ}

theorem rat_pick_spec (hx : 0 < X) (t : AddCircle (1:ℝ)) (i : ℕ) :
    0 < ratDen X t i ∧ ratDen X t i ≤ order X ∧ ratNum X t i < ratDen X t i ∧
      (ratNum X t i).Coprime (ratDen X t i) := by
  have hQ : 0 < order X := lt_of_lt_of_le (by decide : 0 < 2) (order_ge_two hx)
  exact mem_majorArcIndices.mp ((pick_spec hQ).2 (t + sample X i)).1

theorem ratDen_bounds (hb : Block ψ X δ t J V P) (hi : i ∈ J) :
    P ≤ (ratDen X t i : ℝ) ∧ (ratDen X t i : ℝ) < 2*P :=
  (hb.2.2.2 i hi).2.2.2

theorem ratDen_large (hb : Block ψ X δ t J V P) (hP : 4*(S:ℝ)^2 < P) (hi : i ∈ J) :
    4*S^2 < ratDen X t i := by
  exact_mod_cast hP.trans_le (ratDen_bounds hb hi).1

theorem ratPoint_pick_dist (hx : 0 < X) (hb : Block ψ X δ t J V P) (hi : i ∈ J) :
    ‖t + sample X i - ratPoint (ratDen X t) (ratNum X t) i‖ ≤
      1 / (P * Real.sqrt (4*(X:ℝ))) := by
  let x := t + sample X i
  let a := pick (order X) x
  have hp : 0 < P := zero_lt_one.trans_le hb.2.2.1
  have he : x - (arcCenter a : AddCircle (1:ℝ)) = (arcCoordinate a x : AddCircle (1:ℝ)) := by
    have h := lift_arcCoordinate a x
    rw [AddCircle.coe_add] at h
    exact sub_eq_of_eq_add h.symm
  change ‖x - (arcCenter a : AddCircle (1:ℝ))‖ ≤ _
  rw [he, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
    (by rw [abs_one]; exact coordinate_half _ _), div_mul_eq_div_div_swap,
    le_div_iff₀ hp, mul_comm]
  exact (mul_le_mul_of_nonneg_right (ratDen_bounds hb hi).1 (abs_nonneg _)).trans
    (widths hx x).1

private theorem rat_norm_nsmul {x : AddCircle (1:ℝ)} {p : ℕ}
    (h : (p:ℝ) * ‖x‖ ≤ 1/2) : ‖p • x‖ = (p:ℝ) * ‖x‖ := by
  have he : |(p:ℝ) * Additive.offset x| = (p:ℝ) * ‖x‖ := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Additive.offset_norm]
  have hm : ‖(((p:ℝ)*Additive.offset x : ℝ) : AddCircle (1:ℝ))‖ =
      |(p:ℝ) * Additive.offset x| := (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
    (by rw [abs_one, he]; exact h)
  rw [he, ← nsmul_eq_mul, AddCircle.coe_nsmul, Additive.offset_coe] at hm
  exact hm

/-- The same tag and the same original centre cannot occur twice in a bin.
The lower bound on `K` includes both the coarse and fine choices. -/
theorem rat_bin_inj (hx : 0 < X) (hb : Block ψ X δ t J V P)
    (hP : 4*(S:ℝ)^2 < P) (hK : 4*(X:ℝ)/S ≤ K)
    (hw : w ∈ table J S) (hz : z ∈ table J S) (ht : w.2 = z.2)
    (hg : bin X K t w = bin X K t z)
    (he : ratPoint (ratDen X t) (ratNum X t) w.1 = ratPoint (ratDen X t) (ratNum X t) z.1) :
    w.1 = z.1 := by
  obtain ⟨hi, hp⟩ := mem_product.mp hw
  have hj := (mem_product.mp hz).1
  obtain ⟨hs, hu⟩ := mem_Ico.mp (mem_filter.mp hp).1
  have hS : 0 < S := by omega
  have hB : 0 < 4*(X:ℝ)/S := by positivity
  have hk : 0 < K := Nat.cast_pos.mp (hB.trans_le hK)
  have hpos : 0 < P := zero_lt_one.trans_le hb.2.2.1
  have hQ : 2 ≤ Real.sqrt (4*(X:ℝ)) := by
    have h : (2:ℝ) ≤ (order X:ℝ) := by exact_mod_cast order_ge_two hx
    exact h.trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hnear := one_div_le_one_div_of_le (by positivity : 0 < P * 2)
    (mul_le_mul_of_nonneg_left hQ hpos.le)
  have hi' := (ratPoint_pick_dist hx hb hi).trans hnear
  have hj' := (ratPoint_pick_dist hx hb hj).trans hnear
  rw [he] at hi'
  have hdist : ‖t + sample X w.1 - (t + sample X z.1)‖ ≤ 1/P := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (ratPoint (ratDen X t) (ratNum X t) z.1) _).trans
    rw [norm_sub_rev _ (t + sample X z.1)]
    exact (add_le_add hi' hj').trans_eq (by ring)
  have hsmall : (w.2:ℝ) * ‖t + sample X w.1 - (t + sample X z.1)‖ ≤ 1/2 := by
    apply (mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg _)).trans
    rw [mul_one_div, div_le_iff₀ hpos]
    have hs1 : 1 ≤ (S:ℝ) := by exact_mod_cast hS
    have hu' : (w.2:ℝ) < 2*S := by exact_mod_cast hu
    nlinarith
  have hclose : ‖orbitLabel X t w - orbitLabel X t z‖ < 1/(K:ℝ) := cell_close hk hg
  rw [orbitLabel, orbitLabel, ← ht, ← smul_sub, rat_norm_nsmul hsmall] at hclose
  by_contra hne
  have hsep := hb.separated hi hj hne
  rw [dist_eq_norm] at hsep
  apply hclose.not_ge
  calc
    1/(K:ℝ) ≤ 1/(4*(X:ℝ)/S) := one_div_le_one_div_of_le hB hK
    _ = (S:ℝ)*(1/(4*(X:ℝ))) := by rw [one_div_div, mul_one_div]
    _ ≤ _ := mul_le_mul (Nat.cast_le.mpr hs) hsep (by positivity) (Nat.cast_nonneg _)

/-- No same-tag injectivity hypothesis is needed for the actual picked labels. -/
theorem rat_pick_collision (hx : 0 < X) (hb : Block ψ X δ t J V P)
    (hP : 4*(S:ℝ)^2 < P) (hK : 4*(X:ℝ)/S ≤ K)
    (hw : w ∈ table J S) (hz : z ∈ table J S) (hd : ¬ w.2 ∣ ratDen X t w.1)
    (he : ¬ z.2 ∣ ratDen X t z.1) (hne : w ≠ z) (hg : bin X K t w = bin X K t z)
    (h : ratImage (ratDen X t) (ratNum X t) w = ratImage (ratDen X t) (ratNum X t) z) :
    ratDen X t w.1 = ratDen X t z.1 ∧ w.2 ≠ z.2 ∧
      ∀ a ∈ band S, ∀ b ∈ band S, ratImage (ratDen X t) (ratNum X t) (w.1,a) =
        ratImage (ratDen X t) (ratNum X t) (z.1,b) → w.2 = a ∧ z.2 = b := by
  obtain ⟨hi,hp⟩ := mem_product.mp hw
  have hr := (mem_product.mp hz).2
  obtain ⟨hwi,_,_,hwc⟩ := rat_pick_spec hx t w.1
  obtain ⟨hzj,_,_,hzc⟩ := rat_pick_spec hx t z.1
  apply rat_nondiv_collision (ratDen_large hb hP hi) hwc hzj hzc hp hr hd he hne h
  intro ht
  exact rat_bin_inj hx hb hP hK hw hz ht hg (rat_nondiv_cancel hwi hwc hzj hzc
    (mem_filter.mp hp).2 (mem_filter.mp hr).2 hd he h ht)

end Goldbach19.Sample
