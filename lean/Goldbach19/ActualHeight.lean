import Goldbach19.RichLiftSample

/-! # Height of an original sample from its reduced arc centre -/

namespace Goldbach19.Actual

open RichLift LiftGraph Finset
open ArcChoice GoldbachDensityCircle

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma center_gap {c : AddCircle (1 : ℝ)} {q k : ℕ}
    (ho : addOrderOf c = q) (hk : 0 < k) (hlt : k < q) :
    1 ≤ (q : ℝ) * ‖k • c‖ := by
  have hq := hk.trans hlt
  have hne := ((addOrderOf_eq_iff hq).mp ho).2 k hlt hk
  have hd : addOrderOf (k • c) ∣ q := ho ▸ addOrderOf_smul_dvd k
  have hf := addOrderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos hd hq)
  have h := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hf hne
  rw [nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_dvd hq hd))
    (norm_nonneg _))

theorem original_height {X : ℕ} {ψ : ℝ → ℝ} {δ V P : ℝ} {t : AddCircle (1 : ℝ)}
    {J : Finset ℕ} {i : ℕ} {k : ℤ} (hx : 0 < X) (hb : ArcChoice.Block ψ X δ t J V P)
    (hi : i ∈ J) (hk : 0 < k) :
    P / 2 ≤ (k : ℝ) + 4 * (X : ℝ) * err ((k : ℝ) * point X t i) := by
  lift k to ℕ using hk.le
  have hk' : 0 < k := by exact_mod_cast hk
  rw [Int.cast_natCast, err_eq_norm, ← nsmul_eq_mul, AddCircle.coe_nsmul, point_coe]
  let x := t + sample X i
  let a := pick (ExtendedModel.order X) x
  have hp : P / 2 ≤ (a.1 : ℝ) :=
    (half_le_self (zero_le_one.trans hb.2.2.1)).trans (hb.2.2.2 i hi).2.2.2.1
  rcases le_or_gt a.1 k with h | h
  · exact (hp.trans (Nat.cast_le.mpr h)).trans (le_add_of_nonneg_right (by positivity))
  let Q := Real.sqrt (4 * (X : ℝ))
  let c : AddCircle (1 : ℝ) := arcCenter a
  have hQ : 0 < Q := Real.sqrt_pos.mpr (by positivity)
  have hsq : Q * Q = 4 * (X : ℝ) := Real.mul_self_sqrt (by positivity)
  have hm : a ∈ majorArcIndices (ExtendedModel.order X) :=
    ((pick_spec (lt_of_lt_of_le (by decide : 0 < 2) (order_ge_two hx))).2 x).1
  obtain ⟨hq, hle, _, hc⟩ := mem_majorArcIndices.mp hm
  have hqQ : (a.1 : ℝ) ≤ Q := (Nat.cast_le.mpr hle).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have ho : addOrderOf c = a.1 := by
    simpa only [c, arcCenter, mul_one] using
      (AddCircle.addOrderOf_div_of_gcd_eq_one (p := (1 : ℝ)) hq hc.gcd_eq_one)
  have hw : (a.1 : ℝ) * ‖c - x‖ ≤ 1 / Q := by
    have he := lift_arcCoordinate a x
    rw [AddCircle.coe_add] at he
    rw [norm_sub_rev, sub_eq_of_eq_add he.symm, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
      (by rw [abs_one]; exact coordinate_half _ _)]
    exact (widths hx x).1
  have hg : 1 ≤ (k : ℝ) * (1 / Q) + Q * ‖k • x‖ := by
    have ht := norm_le_norm_sub_add (k • c) (k • x)
    rw [← smul_sub] at ht
    refine (center_gap ho hk' h).trans ((mul_le_mul_of_nonneg_left
      (ht.trans (add_le_add norm_nsmul_le le_rfl)) (Nat.cast_nonneg a.1)).trans ?_)
    rw [mul_add, mul_left_comm (a.1 : ℝ) (k : ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right hqQ (norm_nonneg _))
  have hu := mul_le_mul_of_nonneg_right hg hQ.le
  rw [one_mul, add_mul, mul_assoc (k : ℝ), one_div, inv_mul_cancel₀ hQ.ne', mul_one,
    mul_right_comm Q _ Q, hsq] at hu
  exact hp.trans (hqQ.trans hu)

#print axioms original_height

end Goldbach19.Actual
