import Goldbach19.KernelPacking

/-! # Packing points of bounded additive order on a translated arc -/

namespace Goldbach19.Sample

open AddCircle Finset

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- Multiplying any positive lift of the difference by both orders gives
a positive integer, even if the arc crosses the origin. -/
private theorem arc_lift_gap {x y : AddCircle (1:ℝ)} {D d : ℝ} (hd : 0 < D)
    (hx : 0 < addOrderOf x) (hxD : (addOrderOf x:ℝ) ≤ D)
    (hy : 0 < addOrderOf y) (hyD : (addOrderOf y:ℝ) ≤ D)
    (hp : 0 < d) (he : (d : AddCircle (1:ℝ)) = x - y) : 1 ≤ D^2 * d := by
  let q := addOrderOf x * addOrderOf y
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hx hy)
  have hu : (q:ℝ) ≤ D^2 := by
    unfold q
    rw [Nat.cast_mul, sq]
    exact mul_le_mul hxD hyD (Nat.cast_nonneg _) hd.le
  have hxq : q • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_mul_right _ _)
  have hyq : q • y = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_mul_left _ _)
  have hz : (((q:ℝ) * d : ℝ) : AddCircle (1:ℝ)) = 0 := by
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul, he, smul_sub, hxq, hyq, sub_self]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu hp.le)
  by_contra! hlt
  have hm : (q:ℝ) * d ∈ Set.Ico (0:ℝ) 1 := ⟨(mul_pos hq hp).le, hlt⟩
  exact (mul_pos hq hp).ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico hm).mp hz)

/-- A closed arc of radius `R` contains at most `1 + 2*R*D^2` distinct
points of positive additive order at most `D`. -/
theorem arc_count (U : Finset (AddCircle (1:ℝ))) (z : AddCircle (1:ℝ)) {D R : ℝ}
    (hd : 0 < D) (hr : 0 ≤ R)
    (h : ∀ x ∈ U, 0 < addOrderOf x ∧ (addOrderOf x:ℝ) ≤ D ∧ ‖x-z‖ ≤ R) :
    (U.card:ℝ) ≤ 1 + 2*R*D^2 := by
  let a (x : AddCircle (1:ℝ)) := Additive.offset (x - z)
  let t (x : AddCircle (1:ℝ)) := (a x + R) * D^2
  have ha (x) : (a x : AddCircle (1:ℝ)) = x - z := Additive.offset_coe _
  have bounds (x) (hx : x ∈ U) : 0 ≤ t x ∧ t x ≤ 2*R*D^2 := by
    have hb := abs_le.mp (show |a x| ≤ R from (Additive.offset_norm _).le.trans (h x hx).2.2)
    exact ⟨mul_nonneg (by linarith) (sq_nonneg D),
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg D)⟩
  have step (x) (hx : x ∈ U) (y) (hy : y ∈ U) (hlt : a x < a y) : ⌊t x⌋₊ < ⌊t y⌋₊ := by
    have hgap := arc_lift_gap hd (h y hy).1 (h y hy).2.1 (h x hx).1 (h x hx).2.1
      (sub_pos.mpr hlt) (by rw [AddCircle.coe_sub, ha, ha, sub_sub_sub_cancel_right])
    change ⌊t x⌋₊ + 1 ≤ ⌊t y⌋₊
    apply Nat.le_floor
    rw [Nat.cast_add, Nat.cast_one]
    have hf := Nat.floor_le (bounds x hx).1
    unfold t at hf ⊢
    linarith only [hf, hgap]
  calc
    _ ≤ ((range (⌊2*R*D^2⌋₊ + 1)).card:ℝ) := by
      apply Nat.cast_le.mpr
      apply card_le_card_of_injOn (fun x => ⌊t x⌋₊)
      · exact fun x hx => mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (bounds x hx).2))
      · intro x hx y hy he
        rcases lt_trichotomy (a x) (a y) with hlt | heq | hgt
        · exact ((step x hx y hy hlt).ne he).elim
        · exact sub_left_inj.mp (show x - z = y - z by rw [← ha, ← ha, heq])
        · exact ((step y hy x hx hgt).ne he.symm).elim
    _ ≤ _ := by
      rw [card_range, Nat.cast_add, Nat.cast_one]
      linarith only [Nat.floor_le (show 0 ≤ 2*R*D^2 by positivity)]

end Goldbach19.Sample
