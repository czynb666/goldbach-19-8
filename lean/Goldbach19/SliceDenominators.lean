import Goldbach19.CriticalCount

/-! # Denominator counts at the original critical scale

Use the folded bound at the chosen denominator. In particular no new
application of GRH, or new translate of the sampling grid, is needed. -/

namespace Goldbach19.ArcChoice

open ExtendedModel GoldbachDensityCircle AddCircle Finset

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}

theorem Critical.at_denom (hc : Critical X δ t J V P) (hx : 0 < X) (q : ℕ) :
    ((atDenom X q t J).card:ℝ) * V^2 ≤
      2 * (X:ℝ)^(δ/4) * Real.sqrt (4*(X:ℝ))^3 := by
  let Y := 4*(X:ℝ)
  have hy : 1 ≤ Y := by unfold Y; linarith [show 1 ≤ (X:ℝ) by exact_mod_cast hx]
  have hy' := zero_lt_one.trans_le hy
  rcases (atDenom X q t J).eq_empty_or_nonempty with he|⟨j,hj⟩
  · rw [he,card_empty,Nat.cast_zero,zero_mul]
    positivity
  have hp := chosen_multiple hx (t + sample X j)
  dsimp only at hp
  rw [(mem_filter.mp hj).2] at hp
  have hq : (q:ℝ) ≤ Real.sqrt Y :=
    (Nat.cast_le.mpr hp.2.1).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hqX : q ≤ 4*X := by
    have hq' := hq.trans (Real.sqrt_le_iff.mpr ⟨hy'.le,by nlinarith⟩ : Real.sqrt Y ≤ Y)
    unfold Y at hq'
    exact_mod_cast hq'
  have hs : atDenom X q t J ⊆ foldedSet X q t J (1/Real.sqrt Y) := by
    intro k hk
    obtain ⟨hkj,hke⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨hkj,?_⟩
    rw [← hke]
    exact (chosen_multiple hx _).2.2
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (sq_nonneg V)).trans
  apply (hc.2.2.2.2 q _ hp.1 hqX (by positivity : 0 ≤ 1 / Real.sqrt Y)).trans
  have ht : Y * (1/Real.sqrt Y) = Real.sqrt Y := by
    rw [← mul_div_assoc,mul_one,div_eq_iff (Real.sqrt_pos.mpr hy').ne',Real.mul_self_sqrt hy'.le]
  change (X:ℝ)^(δ/4) * Y * ((q:ℝ) + Y * (1/Real.sqrt Y)) ≤ 2 * (X:ℝ)^(δ/4) * Real.sqrt Y^3
  rw [ht,pow_succ,Real.sq_sqrt hy'.le]
  exact (mul_le_mul_of_nonneg_left (add_le_add_left hq (Real.sqrt Y))
    (by positivity : 0 ≤ (X:ℝ)^(δ/4)*Y)).trans_eq (by ring)

theorem Critical.height_count (hc : Critical X δ t J V P) (hx : 0 < X)
    (hb : Block ψ X δ t J V P) :
    P ≤ Real.sqrt (4*(X:ℝ)) ∧
    (J.card:ℝ) * V^2 ≤ 4 * (X:ℝ)^(δ/4) * P * Real.sqrt (4*(X:ℝ))^3 := by
  have hn : 0 < (J.card:ℝ) := lt_trans (by positivity) hc.2.1
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp hn)
  refine ⟨(hb.2.2.2 i hi).2.2.2.1.trans ((Nat.cast_le.mpr
    (chosen_multiple hx (t + sample X i)).2.1).trans (Nat.floor_le (Real.sqrt_nonneg _))),?_⟩
  let A := Icc 1 ⌊2*P⌋₊
  have ha : (A.card:ℝ) ≤ 2*P := by
    simp only [A,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (by linarith [hb.2.2.1])
  have hsub : J ⊆ A.biUnion (fun q => atDenom X q t J) := by
    intro j hj
    let q := (pick (order X) (t + sample X j)).1
    have hq : (q:ℝ) < 2*P := (hb.2.2.2 j hj).2.2.2.2
    exact mem_biUnion.mpr ⟨q,mem_Icc.mpr ⟨(chosen_multiple hx _).1,Nat.le_floor hq.le⟩,
      mem_filter.mpr ⟨hj,rfl⟩⟩
  have hcard : (J.card:ℝ) ≤ ∑ q ∈ A, ((atDenom X q t J).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  apply (mul_le_mul_of_nonneg_right hcard (sq_nonneg V)).trans
  rw [sum_mul]
  apply (sum_le_sum fun q _ => hc.at_denom hx q).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq
  ring

end Goldbach19.ArcChoice
