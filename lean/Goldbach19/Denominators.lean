import Goldbach19.FoldedGrid

/-! # Concentration at one denominator and across a dyadic range -/

namespace Goldbach19.ArcChoice

open ExtendedModel GoldbachDensityCircle AddCircle Finset
open scoped Classical

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X q : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}

theorem chosen_multiple (hx : 0 < X) (x : AddCircle (1:ℝ)) :
    let q := (pick (order X) x).1
    0 < q ∧ q ≤ order X ∧ ‖q • x‖ ≤ 1 / Real.sqrt (4*(X:ℝ)) := by
  have hh := order_ge_two hx
  let i := pick (order X) x
  obtain ⟨hi,hq,_⟩ := mem_majorArcIndices.mp ((pick_spec (show 0 < order X by omega)).2 x).1
  refine ⟨hi,hq,?_⟩
  let b := arcCoordinate i x
  have hc : i.1 • (arcCenter i : AddCircle (1:ℝ)) = 0 := by
    have h : 0 < i.1 := hi
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul,arcCenter,mul_div_cancel₀ _ (by positivity)]
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨(i.2:ℤ),by simp⟩
  have ht := lift_arcCoordinate i x
  rw [AddCircle.coe_add] at ht
  have hs : i.1 • x = i.1 • (b : AddCircle (1:ℝ)) := by
    rw [← ht,smul_add,hc,add_zero]
  refine le_trans ?_ (widths hx x).1
  change ‖i.1 • x‖ ≤ (i.1:ℝ) * |b|
  rw [hs]
  apply norm_nsmul_le.trans_eq
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
    (show |b| ≤ |(1:ℝ)|/2 by rw [abs_one]; exact coordinate_half _ _)]

noncomputable def atDenom (X q : ℕ) (t : AddCircle (1:ℝ)) (J : Finset ℕ) :=
  J.filter fun j => (pick (order X) (t + sample X j)).1 = q

theorem Block.per_denominator (hg : DirichletGRH) (hψ : Cutoff ψ)
    (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (δ : ℝ) (t : AddCircle (1:ℝ)) (J : Finset ℕ)
      (V P : ℝ), 0 < X → Block ψ X δ t J V P → ∀ q : ℕ,
      let Y := 4*(X:ℝ)
      ((atDenom X q t J).card : ℝ) * V^2 ≤
        C * Y * Real.sqrt Y * Real.log (3*Y)^4 := by
  obtain ⟨C,hC,h⟩ := Block.folded hg hψ hreg
  refine ⟨2*C, by positivity, ?_⟩
  intro X δ t J V P hx hb q
  let Y := 4*(X:ℝ)
  have hy : 0 < Y := by unfold Y; positivity
  have hys := Real.sqrt_pos.mpr hy
  rcases (atDenom X q t J).eq_empty_or_nonempty with he|⟨j,hj⟩
  · rw [he,card_empty,Nat.cast_zero,zero_mul]
    dsimp
    positivity
  have hp := chosen_multiple hx (t + sample X j)
  dsimp only at hp
  rw [(mem_filter.mp hj).2] at hp
  have hq : (q:ℝ) ≤ Real.sqrt Y :=
    (Nat.cast_le.mpr hp.2.1).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hqX : q ≤ 4*X := by
    have hy1 : 1 ≤ Y := by unfold Y; linarith [show 1 ≤ (X:ℝ) by exact_mod_cast hx]
    have hq' := hq.trans (Real.sqrt_le_iff.mpr ⟨hy.le,by nlinarith⟩ : Real.sqrt Y ≤ Y)
    unfold Y at hq'
    exact_mod_cast hq'
  have hs : atDenom X q t J ⊆ foldedSet X q t J (1/Real.sqrt Y) := by
    intro k hk
    obtain ⟨hkj,hke⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨hkj,?_⟩
    rw [← hke]
    exact (chosen_multiple hx _).2.2
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (sq_nonneg V)).trans
  apply (h X δ t J V P hx hb q _ hp.1 hqX (by positivity)).trans
  have ht : Y * (1/Real.sqrt Y) = Real.sqrt Y := by
    rw [← mul_div_assoc,mul_one,div_eq_iff hys.ne',Real.mul_self_sqrt hy.le]
  change C * Y * ((q:ℝ) + Y * (1/Real.sqrt Y)) * _ ≤ _
  rw [ht]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_left hq (Real.sqrt Y)) (by positivity : 0 ≤ C * Y))
    (by positivity : 0 ≤ Real.log (3*Y)^4)).trans_eq
  ring

/-- Sum over the original denominators, without changing the grid or height. -/
theorem Block.range_energy (hg : DirichletGRH) (hψ : Cutoff ψ)
    (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (δ : ℝ) (t : AddCircle (1:ℝ)) (J : Finset ℕ)
      (V P : ℝ), 0 < X → Block ψ X δ t J V P → J.Nonempty →
      let D := C * (X:ℝ)^(3/2:ℝ) * Real.log (12*(X:ℝ))^4
      V^2 ≤ D ∧ (J.card:ℝ) * V^2 ≤ P * D := by
  obtain ⟨C,hC,h⟩ := Block.per_denominator hg hψ hreg
  refine ⟨24*C, by positivity, ?_⟩
  intro X δ t J V P hx hb hn
  let D := 8*C * (X:ℝ)^(3/2:ℝ) * Real.log (12*(X:ℝ))^4
  have hd : 0 ≤ D := by unfold D; positivity
  have h1 (q : ℕ) : ((atDenom X q t J).card : ℝ) * V^2 ≤ D := by
    refine (h X δ t J V P hx hb q).trans_eq ?_
    unfold D
    have hxx : 0 < (X:ℝ) := by positivity
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num,
      Real.sqrt_eq_rpow, show (3/2:ℝ) = 1+1/2 by ring, Real.rpow_add hxx,Real.rpow_one,
      show (3:ℝ) * (4*X) = 12*X by ring]
    ring
  let s := range (⌊2*P⌋₊+1)
  have hp := hb.2.2.1
  have hs : (s.card:ℝ) ≤ 3*P := by
    simp only [s,card_range,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ 2*P by linarith)]
  have hsub : J ⊆ s.biUnion (fun q => atDenom X q t J) := by
    intro j hj
    let q := (pick (order X) (t + sample X j)).1
    have hq : (q:ℝ) < 2*P := (hb.2.2.2 j hj).2.2.2.2
    exact mem_biUnion.mpr ⟨q,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hq.le)),
      mem_filter.mpr ⟨hj,rfl⟩⟩
  have hcard : (J.card:ℝ) ≤ ∑ q ∈ s, ((atDenom X q t J).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  constructor
  · obtain ⟨j,hj⟩ := hn
    obtain ⟨q,_,hj'⟩ := mem_biUnion.mp (hsub hj)
    have hl : (1:ℝ) ≤ (atDenom X q t J).card := by
      exact_mod_cast card_pos.mpr (show (atDenom X q t J).Nonempty from ⟨j,hj'⟩)
    apply ((le_mul_of_one_le_left (sq_nonneg _) hl).trans (h1 q)).trans
    apply (show D ≤ 3*D by linarith).trans_eq
    unfold D
    ring
  apply (mul_le_mul_of_nonneg_right hcard (sq_nonneg V)).trans
  rw [sum_mul]
  apply (sum_le_sum fun q _ => h1 q).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hs hd).trans_eq
  unfold D
  ring

end Goldbach19.ArcChoice
