import Goldbach19.DampedKernel

/-! # Sampling a translated geometric kernel on a separated set -/

namespace Goldbach19.Additive

open GoldbachDensityCircle ArcChoice Damped AddCircle Finset
open scoped Classical

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ι : Type*} {Y R : ℝ} {s : Finset ι} {x : ι → AddCircle (1:ℝ)}

noncomputable def offset (x : AddCircle (1:ℝ)) : ℝ := arcCoordinate (1,0) x

theorem offset_coe (x : AddCircle (1:ℝ)) : (offset x : AddCircle (1:ℝ)) = x := by
  simpa only [offset,arcCenter,Nat.cast_zero,zero_div,add_zero] using lift_arcCoordinate (1,0) x

theorem offset_norm (x : AddCircle (1:ℝ)) : |offset x| = ‖x‖ := by
  have hb : |offset x| ≤ |(1:ℝ)| / 2 := by
    rw [abs_one]
    exact coordinate_half _ _
  have h := (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hb
  rw [offset_coe] at h
  exact h.symm

theorem geometric_decay (hY : 1 ≤ Y) (t : AddCircle (1:ℝ)) :
    ‖geom Y t‖ ≤ 4*Y / (1 + Y*‖t‖) := by
  have h := geom_decay hY (show |offset t| ≤ 1/2 from coordinate_half _ _)
  rwa [offset_coe,offset_norm] at h

theorem separated_sum (hY : 4 ≤ Y)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/Y ≤ dist (x i) (x j))
    (z : AddCircle (1:ℝ)) :
    ∑ j ∈ s, 1 / (1 + Y*‖z - x j‖) ≤ 4 * Real.log (3*Y) := by
  have hy : 0 < Y := by linarith
  let a := fun j => offset (z - x j)
  let d := fun j => 1 + Y*‖z - x j‖
  have ha (j) : |a j| = ‖z - x j‖ := offset_norm _
  have hh (j) : ‖z - x j‖ ≤ 1/2 := by
    rw [← ha]
    exact coordinate_half _ _
  have hb (j : ι) : 1 ≤ d j ∧ d j + 1 ≤ 3*Y ∧ (0:ℝ) < 1 ∧ 1 ≤ d j := by
    unfold d
    have h := mul_nonneg hy.le (norm_nonneg (z - x j))
    have h' := mul_le_mul_of_nonneg_left (hh j) hy.le
    exact ⟨by linarith, by linarith,zero_lt_one, by linarith⟩
  have side (u : Finset ι) (hu : u ⊆ s)
      (hs : ∀ i ∈ u, ∀ j ∈ u, |a i - a j| = |‖z-x i‖ - ‖z-x j‖|) :
      ∑ j ∈ u, 1 / d j ≤ 2 * Real.log (3*Y) := by
    have hlog := interval_sum_first u d (fun _ => 1) zero_lt_one
      (show 1 ≤ 3*Y by linarith) (fun i _ => hb i)
    rw [Real.log_one, sub_zero] at hlog
    apply hlog
    intro i hi j hj hn hle
    have hsmall : |a i - a j| ≤ |(1:ℝ)|/2 := by
      rw [hs i hi j hj, abs_one, abs_le]
      constructor <;> linarith [hh i, hh j, norm_nonneg (z - x i), norm_nonneg (z - x j)]
    have he := (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hsmall
    rw [AddCircle.coe_sub, hs i hi j hj] at he
    unfold a at he
    rw [offset_coe, offset_coe, sub_sub_sub_cancel_left] at he
    have hd := hsep i (hu hi) j (hu hj) hn
    rw [dist_comm,dist_eq_norm, he] at hd
    have hor : ‖z - x i‖ ≤ ‖z - x j‖ := by
      unfold d at hle
      exact le_of_mul_le_mul_left (le_of_add_le_add_left hle) hy
    rw [abs_of_nonpos (sub_nonpos.mpr hor), div_le_iff₀ hy] at hd
    unfold d
    linarith
  let p (i : ι) := 0 ≤ a i
  have h1 := side (s.filter p) (filter_subset _ _) (by
    intro i hi j hj
    rw [← ha, ← ha, abs_of_nonneg (show 0 ≤ a i from (mem_filter.mp hi).2),
      abs_of_nonneg (show 0 ≤ a j from (mem_filter.mp hj).2)])
  have h2 := side (s.filter fun i => ¬ p i) (filter_subset _ _) (by
    intro i hi j hj
    rw [← ha, ← ha, abs_of_neg (show a i < 0 from lt_of_not_ge (mem_filter.mp hi).2),
      abs_of_neg (show a j < 0 from lt_of_not_ge (mem_filter.mp hj).2),neg_sub_neg, abs_sub_comm])
  change (∑ j ∈ s, 1 / d j) ≤ _
  rw [← sum_filter_add_sum_filter_not s p]
  linarith only [h1,h2]


theorem geometric_sum (hY : 4 ≤ Y) (hr : 0 ≤ R)
    (hs : ∀ i ∈ s, ‖x i‖ ≤ R)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/Y ≤ dist (x i) (x j))
    (z : AddCircle (1:ℝ)) :
    ∑ i ∈ s, ‖geom Y (z - x i)‖^2 ≤
      64 * Y^2 * (1 + Y*R) * Real.log (3*Y) / (1 + Y*‖z‖) := by
  have hy : 0 < Y := by linarith
  let L := 16 * Y^2 * (1 + Y*R) / (1 + Y*‖z‖)
  have hL : 0 ≤ L := by unfold L; positivity
  calc
    _ ≤ L * ∑ i ∈ s, 1 / (1 + Y*‖z - x i‖) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      apply (pow_le_pow_left₀ (norm_nonneg _) (geometric_decay (by linarith : 1 ≤ Y) (z - x i)) 2).trans
      have hn : ‖z‖ ≤ ‖z - x i‖ + R := by
        linarith only [norm_sub_norm_le z (x i),hs i hi]
      have ht : 1 + Y*‖z‖ ≤ (1+Y*R) * (1+Y*‖z - x i‖) := by
        linarith only [mul_le_mul_of_nonneg_left hn hy.le,
          show 0 ≤ Y^2 * R * ‖z-x i‖ by positivity]
      unfold L
      field_simp
      nlinarith only [ht]
    _ ≤ L * (4 * Real.log (3*Y)) := mul_le_mul_of_nonneg_left (separated_sum hY hsep z) hL
    _ = _ := by unfold L; ring

end Goldbach19.Additive
