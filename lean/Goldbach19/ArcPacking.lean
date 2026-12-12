import Goldbach19.ArcChoice

/-!
# Packing the omitted rational centres

Use a disjoint real interval of length 1/(4Qq) starting at each absolute
displacement on one side of the observation. Integrating 1/t on each
interval amounts to a difference of logarithms. The finite argument only
needs the spacing and the lower bound for omitted centres.
-/

namespace Goldbach19.ArcChoice

open GoldbachDensityCircle AddCircle Finset

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem step_log {d r : ℝ} (hd : 0 < d) (hr : 0 < r) (h : r ≤ d) :
    r / d ≤ 2 * (Real.log (d+r) - Real.log d) := by
  have hdr : 0 < d+r := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hdr hd)
  rw [Real.log_div hdr.ne' hd.ne', inv_div] at hlog
  calc
    _ ≤ 2 * (1 - d / (d+r)) := by field_simp; nlinarith
    _ ≤ _ := by linarith

/-- A finite logarithmic sum on a family of nonoverlapping intervals. -/
theorem interval_sum_first {ι : Type*} (s : Finset ι) (d r : ι → ℝ)
    {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U)
    (hb : ∀ i ∈ s, L ≤ d i ∧ d i + r i ≤ U ∧ 0 < r i ∧ r i ≤ d i)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d i ≤ d j → d i + r i ≤ d j) :
    ∑ i ∈ s, (r i / d i) ≤ 2 * (Real.log U - Real.log L) := by
  classical
  induction s using Finset.strongInductionOn generalizing L with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty]
      linarith [Real.log_le_log hL hLU]
    obtain ⟨i, hi, hmin⟩ := exists_min_image s d h
    obtain ⟨hl, hu, hr, hd⟩ := hb i hi
    have hdi := lt_of_lt_of_le hL hl
    have ht := ih (s.erase i) (erase_ssubset hi)
      (show 0 < d i + r i by positivity) hu (by
        intro j hj
        obtain ⟨hne, hj'⟩ := mem_erase.mp hj
        exact ⟨hs i hi j hj' hne.symm (hmin j hj'), (hb j hj').2⟩)
      (fun a ha b hb' => hs a (mem_of_mem_erase ha) b (mem_of_mem_erase hb'))
    rw [← sum_erase_add _ _ hi]
    linarith only [ht, step_log hdi hr hd, Real.log_le_log hL hl]

theorem interval_sum {ι : Type*} (s : Finset ι) (d r : ι → ℝ)
    {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U)
    (hb : ∀ i ∈ s, L ≤ d i ∧ d i + r i ≤ U ∧ 0 < r i ∧ r i ≤ d i)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d i ≤ d j → d i + r i ≤ d j) :
    ∑ i ∈ s, (r i / d i) ^ 2 ≤ 2 * (Real.log U - Real.log L) := by
  apply le_trans _ (interval_sum_first s d r hL hLU hb hs)
  apply sum_le_sum
  intro i hi
  obtain ⟨hl, _, hr, hd⟩ := hb i hi
  have hp := hL.trans_le hl
  have ht : r i / d i ≤ 1 := (div_le_one hp).mpr hd
  nlinarith [div_nonneg hr.le hp.le]

variable {Q : ℕ} {i j : ℕ × ℕ} {x : AddCircle (1 : ℝ)}

/-- Even at the period seam the signed coordinates of two distinct
centres are separated by more than the indicated inner radius. -/
theorem coordinate_gap (hi : i ∈ majorArcIndices Q) (hj : j ∈ majorArcIndices Q)
    (hne : i ≠ j) (x : AddCircle (1 : ℝ)) :
    1 / (4 * (Q : ℝ) * i.1) < |arcCoordinate i x - arcCoordinate j x| := by
  have hQ : 0 < (Q : ℝ) := by
    exact_mod_cast (mem_majorArcIndices.mp hi).1.trans_le (mem_majorArcIndices.mp hi).2.1
  by_contra! hsmall
  apply hne
  apply unique_arc_of_equal_lifts (X := 4 * (Q : ℝ)) (P := 1)
    (by positivity) zero_le_one (by linarith) hi hj
    (s := arcCoordinate i x - arcCoordinate j x) (t := 0)
  · simpa only [arcWidth, mul_comm (i.1 : ℝ)] using hsmall
  · rw [abs_zero, arcWidth]
    positivity
  · rw [show arcCoordinate i x - arcCoordinate j x + arcCenter i =
        (arcCoordinate i x + arcCenter i) - arcCoordinate j x by ring,
      AddCircle.coe_sub, lift_arcCoordinate, zero_add]
    have he := lift_arcCoordinate j x
    rw [AddCircle.coe_add] at he
    exact sub_eq_of_eq_add' he.symm

theorem coordinate_half (i : ℕ × ℕ) (x : AddCircle (1 : ℝ)) :
    |arcCoordinate i x| ≤ 1 / 2 := by
  have h := (AddCircle.equivIoc 1 (-1/2)
    (x - (arcCenter i : AddCircle (1 : ℝ)))).property
  change -1 / 2 < arcCoordinate i x ∧ arcCoordinate i x ≤ -1 / 2 + 1 at h
  rw [abs_le]
  constructor <;> linarith

/-- Omit exactly the selected centre. The factor 64 is absolute. -/
theorem omitted_sum (hp : Preferred Q i x) (hQ : 0 < Q) :
    ∑ j ∈ (majorArcIndices Q).erase i, (1 / cost j x) ^ 2 ≤
      64 * (Q : ℝ) ^ 2 * Real.log (2 * (Q : ℝ) ^ 2) := by
  let s := (majorArcIndices Q).erase i
  let d := fun j => |arcCoordinate j x|
  let r := fun j : ℕ × ℕ => 1 / (4 * (Q : ℝ) * j.1)
  let L := 1 / (2 * (Q : ℝ) ^ 2)
  have hq : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hpos : 0 < (Q : ℝ) := by linarith
  have hl : 0 < L := by unfold L; positivity
  have hu : L ≤ 1 := (div_le_one (by positivity : 0 < 2 * (Q : ℝ) ^ 2)).mpr (by nlinarith)
  have hb (j) (hj : j ∈ s) : L ≤ d j ∧ d j + r j ≤ 1 ∧ 0 < r j ∧ r j ≤ d j := by
    obtain ⟨hne, hj'⟩ := mem_erase.mp hj
    have hjp : 0 < (j.1 : ℝ) := by exact_mod_cast (mem_majorArcIndices.mp hj').1
    have hjq : (j.1 : ℝ) ≤ Q := by exact_mod_cast (mem_majorArcIndices.mp hj').2.1
    have hh := hp.other hQ j hj' hne
    change 1 / (2 * (Q : ℝ)) ≤ (j.1 : ℝ) * d j at hh
    have ha : 1 / (2 * (Q : ℝ) * j.1) ≤ d j := by
      rw [← div_div, div_le_iff₀ hjp, mul_comm (d j)]
      exact hh
    have hr : r j ≤ d j :=
      (one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_pos hpos hjp] :
        2 * (Q : ℝ) * j.1 ≤ 4 * (Q : ℝ) * j.1)).trans ha
    refine ⟨?_, ?_, by unfold r; positivity, hr⟩
    · exact (one_div_le_one_div_of_le (by positivity)
        (show 2 * (Q : ℝ) * j.1 ≤ 2 * (Q : ℝ) ^ 2 by nlinarith)).trans ha
    · have : d j ≤ 1 / 2 := coordinate_half _ _
      linarith
  have hside (a : Finset (ℕ × ℕ)) (ha : a ⊆ s)
      (hs : ∀ j ∈ a, ∀ k ∈ a, |arcCoordinate j x - arcCoordinate k x| = |d j - d k|) :
      ∑ j ∈ a, (r j / d j) ^ 2 ≤ 2 * (Real.log 1 - Real.log L) := by
    refine interval_sum a d r hl hu (fun j hj => hb j (ha hj)) ?_
    intro j hj k hk hne hle
    have hg := coordinate_gap (mem_of_mem_erase (ha hj)) (mem_of_mem_erase (ha hk)) hne x
    rw [hs j hj k hk, abs_of_nonpos (sub_nonpos.mpr hle)] at hg
    change r j < _ at hg
    linarith
  let p := fun j => 0 ≤ arcCoordinate j x
  have hplus := hside (s.filter p) (filter_subset _ _) (by
    intro j hj k hk
    dsimp only [d]
    rw [abs_of_nonneg (show 0 ≤ arcCoordinate j x from (mem_filter.mp hj).2),
      abs_of_nonneg (show 0 ≤ arcCoordinate k x from (mem_filter.mp hk).2)])
  have hminus := hside (s.filter fun j => ¬ p j) (filter_subset _ _) (by
    intro j hj k hk
    have hj' : arcCoordinate j x < 0 := lt_of_not_ge (mem_filter.mp hj).2
    have hk' : arcCoordinate k x < 0 := lt_of_not_ge (mem_filter.mp hk).2
    dsimp only [d]
    rw [abs_of_neg hj', abs_of_neg hk', neg_sub_neg, abs_sub_comm])
  have hsum : ∑ j ∈ s, (r j / d j) ^ 2 ≤ 4 * Real.log (2 * (Q : ℝ) ^ 2) := by
    rw [← sum_filter_add_sum_filter_not s p]
    simp only [L, one_div, Real.log_inv, Real.log_one] at hplus hminus
    linarith
  calc
    _ = (4 * (Q : ℝ)) ^ 2 * ∑ j ∈ s, (r j / d j) ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hjp : 0 < (j.1 : ℝ) := by
        exact_mod_cast (mem_majorArcIndices.mp (mem_of_mem_erase hj)).1
      have hd := lt_of_lt_of_le hl (hb j hj).1
      change (1 / ((j.1 : ℝ) * d j)) ^ 2 = _ * (r j / d j) ^ 2
      unfold r
      field_simp
    _ ≤ (4 * (Q : ℝ)) ^ 2 * (4 * Real.log (2 * (Q : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end Goldbach19.ArcChoice
