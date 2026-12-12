import Mathlib

namespace KcDeviation

open Real Complex MeasureTheory Set Finset
open scoped Topology Interval

noncomputable section

/-- Fundamental Theorem of Calculus Sobolev bound (Eq. 37 in Karalis-Cleveland):
    For C^1 g : ℝ → ℂ on [a, b] with a < b,
    ‖g x‖² ≤ (b - a)⁻¹ ∫_a^b ‖g t‖² dt + 2 ∫_a^b ‖g' t‖ * ‖g t‖ dt. -/
theorem sobolev_sup_sq_le {a b : ℝ} (hab : a < b) {g g' : ℝ → ℂ}
    (hg : ∀ t ∈ Set.uIcc a b, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Set.uIcc a b)) :
    ∀ x ∈ Set.Icc a b,
      ‖g x‖ ^ 2 ≤ (b - a)⁻¹ * (∫ t in a..b, ‖g t‖ ^ 2) +
        2 * (∫ t in a..b, ‖g' t‖ * ‖g t‖) := by
  have hg_cont : ContinuousOn g (Set.uIcc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hnorm_sq_deriv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun u => ‖g u‖ ^ 2) (2 * ((g' t).re * (g t).re + (g' t).im * (g t).im)) t := by
    intro t ht
    have hre : HasDerivAt (fun u => (g u).re) (g' t).re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hg t ht)
    have him : HasDerivAt (fun u => (g u).im) (g' t).im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hg t ht)
    have hsum := (hre.pow 2).add (him.pow 2)
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)).congr_deriv (by ring)
    simp only [Pi.add_apply, Pi.pow_apply]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hderiv_cont : ContinuousOn (fun t => 2 * ((g' t).re * (g t).re + (g' t).im * (g t).im)) (Set.uIcc a b) := by
    have hre_g : ContinuousOn (fun t => (g t).re) (Set.uIcc a b) := Complex.continuous_re.comp_continuousOn hg_cont
    have him_g : ContinuousOn (fun t => (g t).im) (Set.uIcc a b) := Complex.continuous_im.comp_continuousOn hg_cont
    have hre_g' : ContinuousOn (fun t => (g' t).re) (Set.uIcc a b) := Complex.continuous_re.comp_continuousOn hg'_cont
    have him_g' : ContinuousOn (fun t => (g' t).im) (Set.uIcc a b) := Complex.continuous_im.comp_continuousOn hg'_cont
    exact continuousOn_const.mul ((hre_g'.mul hre_g).add (him_g'.mul him_g))
  have hprod_cont : ContinuousOn (fun t => ‖g' t‖ * ‖g t‖) (Set.uIcc a b) :=
    hg'_cont.norm.mul hg_cont.norm
  have hsq_cont : ContinuousOn (fun t => ‖g t‖ ^ 2) (Set.uIcc a b) :=
    hg_cont.norm.pow 2
  have hcs : ∀ t : ℝ, |2 * ((g' t).re * (g t).re + (g' t).im * (g t).im)| ≤ 2 * (‖g' t‖ * ‖g t‖) := by
    intro t
    have hsq : ((g' t).re * (g t).re + (g' t).im * (g t).im) ^ 2 ≤ (‖g' t‖ * ‖g t‖) ^ 2 := by
      rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      nlinarith [sq_nonneg ((g' t).re * (g t).im - (g' t).im * (g t).re)]
    have habs : |(g' t).re * (g t).re + (g' t).im * (g t).im| ≤ ‖g' t‖ * ‖g t‖ := by
      have h1 : |(g' t).re * (g t).re + (g' t).im * (g t).im| ^ 2 ≤ (‖g' t‖ * ‖g t‖) ^ 2 := by
        rwa [sq_abs]
      nlinarith [abs_nonneg ((g' t).re * (g t).re + (g' t).im * (g t).im),
        mul_nonneg (norm_nonneg (g' t)) (norm_nonneg (g t))]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hpair : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      ‖g x‖ ^ 2 - ‖g y‖ ^ 2 ≤ 2 * (∫ t in a..b, ‖g' t‖ * ‖g t‖) := by
    intro x hx y hy
    have hsub : Set.uIcc y x ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab.le]
      exact Set.uIcc_subset_Icc hy hx
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hnorm_sq_deriv t (hsub ht)) (hderiv_cont.mono hsub).intervalIntegrable
    rw [← hftc]
    have hle_abs : (∫ t in y..x, 2 * ((g' t).re * (g t).re + (g' t).im * (g t).im)) ≤
        |∫ t in y..x, 2 * ((g' t).re * (g t).re + (g' t).im * (g t).im)| := le_abs_self _
    have h1 : |∫ t in y..x, 2 * ((g' t).re * (g t).re + (g' t).im * (g t).im)| ≤
        ∫ t in (min y x)..(max y x), 2 * (‖g' t‖ * ‖g t‖) := by
      have hsub_mm : Set.Icc (min y x) (max y x) ⊆ Set.uIcc a b := by
        rw [Set.uIcc_of_le hab.le]
        intro t ht
        exact ⟨le_trans (le_min hy.1 hx.1) ht.1, le_trans ht.2 (max_le hy.2 hx.2)⟩
      have hint_abs : IntervalIntegrable (fun t => 2 * (‖g' t‖ * ‖g t‖)) volume (min y x) (max y x) := by
        apply ContinuousOn.intervalIntegrable_of_Icc (min_le_max)
        exact (continuousOn_const.mul hprod_cont).mono hsub_mm
      rcases le_total y x with hyx | hxy
      · rw [min_eq_left hyx, max_eq_right hyx] at hint_abs ⊢
        exact (intervalIntegral.norm_integral_le_integral_norm hyx).trans
          (intervalIntegral.integral_mono_on hyx ((hderiv_cont.mono hsub).norm.intervalIntegrable)
            hint_abs fun t _ => hcs t)
      · rw [min_eq_right hxy, max_eq_left hxy] at hint_abs ⊢
        rw [intervalIntegral.integral_symm, abs_neg]
        have hsub' : Set.uIcc x y ⊆ Set.uIcc a b := by rwa [Set.uIcc_comm]
        exact (intervalIntegral.norm_integral_le_integral_norm hxy).trans
          (intervalIntegral.integral_mono_on hxy ((hderiv_cont.mono hsub').norm.intervalIntegrable)
            hint_abs fun t _ => hcs t)
    have h2 : (∫ t in (min y x)..(max y x), 2 * (‖g' t‖ * ‖g t‖)) ≤
        ∫ t in a..b, 2 * (‖g' t‖ * ‖g t‖) := by
      have ha_le : a ≤ min y x := le_min hy.1 hx.1
      have hb_ge : max y x ≤ b := max_le hy.2 hx.2
      have hnn : ∀ t ∈ Set.Icc a b, 0 ≤ 2 * (‖g' t‖ * ‖g t‖) := fun t _ => by positivity
      have hint_ab : IntervalIntegrable (fun t => 2 * (‖g' t‖ * ‖g t‖)) volume a b :=
        (continuousOn_const.mul hprod_cont).intervalIntegrable
      have hint_am : IntervalIntegrable (fun t => 2 * (‖g' t‖ * ‖g t‖)) volume a (min y x) :=
        hint_ab.mono_set (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le hab.le ▸ ⟨ha_le, le_trans min_le_max hb_ge⟩))
      have hint_mm : IntervalIntegrable (fun t => 2 * (‖g' t‖ * ‖g t‖)) volume (min y x) (max y x) :=
        hint_ab.mono_set (Set.uIcc_subset_uIcc
          (Set.uIcc_of_le hab.le ▸ ⟨ha_le, le_trans min_le_max hb_ge⟩)
          (Set.uIcc_of_le hab.le ▸ ⟨le_trans ha_le min_le_max, hb_ge⟩))
      have hint_mb : IntervalIntegrable (fun t => 2 * (‖g' t‖ * ‖g t‖)) volume (max y x) b :=
        hint_ab.mono_set (Set.uIcc_subset_uIcc_right (Set.uIcc_of_le hab.le ▸ ⟨le_trans ha_le min_le_max, hb_ge⟩))
      have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals hint_am hint_mm).symm
      have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals (hint_am.trans hint_mm) hint_mb).symm
      have hnn1 : 0 ≤ ∫ t in a..(min y x), 2 * (‖g' t‖ * ‖g t‖) :=
        intervalIntegral.integral_nonneg ha_le (fun t ht => hnn t ⟨ht.1, le_trans ht.2 (le_trans min_le_max hb_ge)⟩)
      have hnn2 : 0 ≤ ∫ t in (max y x)..b, 2 * (‖g' t‖ * ‖g t‖) :=
        intervalIntegral.integral_nonneg hb_ge (fun t ht => hnn t ⟨le_trans ha_le (le_trans min_le_max ht.1), ht.2⟩)
      linarith
    simp_rw [intervalIntegral.integral_const_mul] at hle_abs h1 h2 ⊢
    linarith
  intro x hx
  set M := 2 * (∫ t in a..b, ‖g' t‖ * ‖g t‖)
  have hint_const : IntervalIntegrable (fun _ : ℝ => ‖g x‖ ^ 2 - M) volume a b :=
    intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on hab.le hint_const hsq_cont.intervalIntegrable
    (fun y hy => by linarith [hpair x hx y hy])
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdiv := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hba.le)
  have hcan : (b - a)⁻¹ * ((b - a) * (‖g x‖ ^ 2 - M)) = ‖g x‖ ^ 2 - M := by
    rw [← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul]
  rw [hcan] at hdiv
  have hgoal : ‖g x‖ ^ 2 - 2 * ∫ t in a..b, ‖g' t‖ * ‖g t‖ ≤ (b - a)⁻¹ * ∫ t in a..b, ‖g t‖ ^ 2 := hdiv
  linarith

/-- Dirichlet's approximation theorem: for any real α and integer T ≥ 1,
    there exist 1 ≤ r ≤ T and a₀ ∈ ℤ with |r * α - a₀| ≤ 1 / (T + 1). -/
theorem dirichlet_approx (α : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∃ (r : ℕ) (a₀ : ℤ), 1 ≤ r ∧ r ≤ T ∧ |(r : ℝ) * α - (a₀ : ℝ)| ≤ 1 / ((T : ℝ) + 1) := by
  -- Actually pigeonhole into T+1 boxes? No, 0..T has T+1 values, and if any falls in
  -- [0, 1/(T+1)) or [T/(T+1), 1) for i >= 1 we are done; otherwise all T values i = 1..T
  -- fall in the T-1 boxes [1/(T+1), 2/(T+1)), ..., [(T-1)/(T+1), T/(T+1))!
  by_cases hex : ∃ i : Fin (T + 1), 1 ≤ i.val ∧
      (Int.fract ((i.val : ℝ) * α) ≤ 1 / ((T : ℝ) + 1) ∨
       1 - 1 / ((T : ℝ) + 1) ≤ Int.fract ((i.val : ℝ) * α))
  · obtain ⟨i, hi1, hlow | hhigh⟩ := hex
    · refine ⟨i.val, ⌊(i.val : ℝ) * α⌋, hi1, Nat.lt_succ_iff.mp i.isLt, ?_⟩
      have hfr : (i.val : ℝ) * α - (⌊(i.val : ℝ) * α⌋ : ℝ) = Int.fract ((i.val : ℝ) * α) := rfl
      rw [hfr, abs_of_nonneg (Int.fract_nonneg _)]
      exact hlow
    · refine ⟨i.val, ⌊(i.val : ℝ) * α⌋ + 1, hi1, Nat.lt_succ_iff.mp i.isLt, ?_⟩
      have hfr : (i.val : ℝ) * α - ((⌊(i.val : ℝ) * α⌋ + 1 : ℤ) : ℝ) = Int.fract ((i.val : ℝ) * α) - 1 := by
        push_cast; simp only [Int.fract]; ring
      rw [hfr, abs_of_nonpos (by linarith [Int.fract_lt_one ((i.val : ℝ) * α)])]
      linarith
  · push Not at hex
    have hTpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    -- Map Fin T (representing i = 1..T) into Fin (T - 1) (boxes 1..T-1)
    have hT2 : 2 ≤ T := by
      by_contra hlt
      have hT1 : T = 1 := by omega
      subst hT1
      have h := hex ⟨1, by omega⟩ (by norm_num)
      norm_num at h
      linarith
    let box : Fin T → Fin (T - 1) := fun j =>
      ⟨⌊Int.fract (((j.val + 1 : ℕ) : ℝ) * α) * ((T : ℝ) + 1)⌋₊ - 1, by
        have hjlt := j.isLt
        have h := hex ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Nat.succ_le_succ (Nat.zero_le _))
        have hlt1 : Int.fract (((j.val + 1 : ℕ) : ℝ) * α) < 1 - 1 / ((T : ℝ) + 1) := h.2
        have hmul : Int.fract (((j.val + 1 : ℕ) : ℝ) * α) * ((T : ℝ) + 1) < (T : ℝ) := by
          have := mul_lt_mul_of_pos_right hlt1 hTpos
          have hrhs : (1 - 1 / ((T : ℝ) + 1)) * ((T : ℝ) + 1) = (T : ℝ) := by
            field_simp [hTpos.ne']; ring
          linarith
        have hfl_lt : ⌊Int.fract (((j.val + 1 : ℕ) : ℝ) * α) * ((T : ℝ) + 1)⌋₊ < T :=
          (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hTpos.le)).mpr hmul
        omega⟩
    have hcard : Fintype.card (Fin (T - 1)) < Fintype.card (Fin T) := by
      simp only [Fintype.card_fin]; omega
    obtain ⟨j₁, j₂, hne, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
    wlog hlt : j₁.val < j₂.val generalizing j₁ j₂
    · exact this j₂ j₁ hne.symm hbox.symm (by omega)
    have hge1 : ∀ j : Fin T, 1 ≤ ⌊Int.fract (((j.val + 1 : ℕ) : ℝ) * α) * ((T : ℝ) + 1)⌋₊ := by
      intro j
      have hjlt := j.isLt
      have h := (hex ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Nat.succ_le_succ (Nat.zero_le _))).1
      apply Nat.le_floor
      have hmul := mul_lt_mul_of_pos_right h hTpos
      have hlhs : 1 / ((T : ℝ) + 1) * ((T : ℝ) + 1) = 1 := by field_simp [hTpos.ne']
      rw [Nat.cast_one]; linarith
    have heq_fl : ⌊Int.fract (((j₁.val + 1 : ℕ) : ℝ) * α) * ((T : ℝ) + 1)⌋₊ =
        ⌊Int.fract (((j₂.val + 1 : ℕ) : ℝ) * α) * ((T : ℝ) + 1)⌋₊ := by
      have hval := congrArg Fin.val hbox
      dsimp [box] at hval
      have h1 := hge1 j₁
      have h2 := hge1 j₂
      omega
    set m : ℕ := ⌊Int.fract (((j₁.val + 1 : ℕ) : ℝ) * α) * ((T : ℝ) + 1)⌋₊
    have hm1 : (m : ℝ) ≤ Int.fract (((j₁.val + 1 : ℕ) : ℝ) * α) * ((T : ℝ) + 1) ∧
        Int.fract (((j₁.val + 1 : ℕ) : ℝ) * α) * ((T : ℝ) + 1) < (m : ℝ) + 1 :=
      ⟨Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hTpos.le), Nat.lt_floor_add_one _⟩
    have hm2 : (m : ℝ) ≤ Int.fract (((j₂.val + 1 : ℕ) : ℝ) * α) * ((T : ℝ) + 1) ∧
        Int.fract (((j₂.val + 1 : ℕ) : ℝ) * α) * ((T : ℝ) + 1) < (m : ℝ) + 1 := by
      rw [heq_fl]
      exact ⟨Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hTpos.le), Nat.lt_floor_add_one _⟩
    have hdiff_mul : |Int.fract (((j₂.val + 1 : ℕ) : ℝ) * α) - Int.fract (((j₁.val + 1 : ℕ) : ℝ) * α)| *
        ((T : ℝ) + 1) ≤ 1 := by
      rw [← abs_of_pos hTpos, ← abs_mul, sub_mul, abs_le]
      constructor <;> linarith
    have hj2lt := j₂.isLt
    refine ⟨j₂.val - j₁.val, ⌊((j₂.val + 1 : ℕ) : ℝ) * α⌋ - ⌊((j₁.val + 1 : ℕ) : ℝ) * α⌋,
      by omega, by omega, ?_⟩
    have hrew : ((j₂.val - j₁.val : ℕ) : ℝ) * α -
        ((⌊((j₂.val + 1 : ℕ) : ℝ) * α⌋ - ⌊((j₁.val + 1 : ℕ) : ℝ) * α⌋ : ℤ) : ℝ) =
        Int.fract (((j₂.val + 1 : ℕ) : ℝ) * α) - Int.fract (((j₁.val + 1 : ℕ) : ℝ) * α) := by
      have hcast : ((j₂.val - j₁.val : ℕ) : ℝ) = ((j₂.val + 1 : ℕ) : ℝ) - ((j₁.val + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hlt)]; push_cast; ring
      rw [hcast]
      push_cast
      simp only [Int.fract]
      ring
    rw [hrew, le_div_iff₀ hTpos]
    exact hdiff_mul

/-- Discrete Schur test for 1 / (1 + (l - k)^2). -/
lemma sum_inv_one_add_sq_le (S : Finset ℕ) (m : ℕ → ℝ) (_hm : ∀ l, 0 ≤ m l) :
    ∑ l ∈ S, ∑ k ∈ S, m l * m k / (1 + ((l : ℝ) - (k : ℝ)) ^ 2) ≤
      6 * ∑ l ∈ S, (m l) ^ 2 := by
  have hcol : ∀ l : ℕ, ∑ k ∈ S, (1 : ℝ) / (1 + ((l : ℝ) - (k : ℝ)) ^ 2) ≤ 6 := by
    intro l
    have hsplit : S = (S.filter (fun k => k ≤ l)) ∪ (S.filter (fun k => l < k)) := by
      ext k; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h : k ≤ l <;> simp [h, show ¬ k ≤ l → l < k by omega]
    have hdisj : Disjoint (S.filter (fun k => k ≤ l)) (S.filter (fun k => l < k)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hpart_le : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 : ℝ) / (1 + (j : ℝ) ^ 2) ≤ 3 := by
      intro n
      cases n with
      | zero => simp
      | succ n =>
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), add_zero, div_one]
        have htail : ∑ j ∈ Finset.range n, (1 : ℝ) / (1 + ((j + 1 : ℕ) : ℝ) ^ 2) ≤ 2 := by
          have htele : ∀ r : ℕ, ∑ j ∈ Finset.range r, ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) - 1 / ((j + 2 : ℕ) : ℝ)) =
              1 - 1 / ((r + 1 : ℕ) : ℝ) := by
            intro r
            induction r with
            | zero => simp
            | succ r ihr =>
              rw [Finset.sum_range_succ, ihr]; ring
          calc ∑ j ∈ Finset.range n, (1 : ℝ) / (1 + ((j + 1 : ℕ) : ℝ) ^ 2)
              ≤ ∑ j ∈ Finset.range n, 2 * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) - 1 / ((j + 2 : ℕ) : ℝ)) := by
                apply Finset.sum_le_sum
                intro j _
                have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
                have hj2 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
                have hdiff : 2 * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) - 1 / ((j + 2 : ℕ) : ℝ)) =
                    2 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) := by
                  field_simp [hj1.ne', hj2.ne']; push_cast; ring
                rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
                have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
                push_cast; nlinarith
            _ = 2 * (1 - 1 / ((n + 1 : ℕ) : ℝ)) := by rw [← Finset.mul_sum, htele n]
            _ ≤ 2 := by linarith [show (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) by positivity]
        linarith
    rw [hsplit, Finset.sum_union hdisj]
    -- Bound left sum (k <= l) via j = l - k
    have hleft : ∑ k ∈ S.filter (fun k => k ≤ l), (1 : ℝ) / (1 + ((l : ℝ) - (k : ℝ)) ^ 2) ≤ 3 := by
      have hinj : Set.InjOn (fun k => l - k) (S.filter (fun k => k ≤ l) : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        omega
      have himg : (S.filter (fun k => k ≤ l)).image (fun k => l - k) ⊆ Finset.range (l + 1) := by
        intro j hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_range.mpr (by omega)
      have heq : ∑ k ∈ S.filter (fun k => k ≤ l), (1 : ℝ) / (1 + ((l : ℝ) - (k : ℝ)) ^ 2) =
          ∑ j ∈ (S.filter (fun k => k ≤ l)).image (fun k => l - k), (1 : ℝ) / (1 + (j : ℝ) ^ 2) := by
        rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
        apply Finset.sum_congr rfl
        intro k hk
        have hkl := (Finset.mem_filter.mp hk).2
        rw [Nat.cast_sub hkl]
      rw [heq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)).trans (hpart_le (l + 1))
    -- Bound right sum (l < k) via j = k - l
    have hright : ∑ k ∈ S.filter (fun k => l < k), (1 : ℝ) / (1 + ((l : ℝ) - (k : ℝ)) ^ 2) ≤ 3 := by
      set M := (S.sup id) + 1
      have hinj : Set.InjOn (fun k => k - l) (S.filter (fun k => l < k) : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        omega
      have himg : (S.filter (fun k => l < k)).image (fun k => k - l) ⊆ Finset.range M := by
        intro j hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        have hkS := (Finset.mem_filter.mp hk).1
        have hle : k ≤ S.sup id := Finset.le_sup (f := id) hkS
        exact Finset.mem_range.mpr (by omega)
      have heq : ∑ k ∈ S.filter (fun k => l < k), (1 : ℝ) / (1 + ((l : ℝ) - (k : ℝ)) ^ 2) =
          ∑ j ∈ (S.filter (fun k => l < k)).image (fun k => k - l), (1 : ℝ) / (1 + (j : ℝ) ^ 2) := by
        rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
        apply Finset.sum_congr rfl
        intro k hk
        have hlk := (Finset.mem_filter.mp hk).2
        rw [Nat.cast_sub hlk.le]
        congr 2; ring
      rw [heq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)).trans (hpart_le M)
    linarith
  have hstep : ∑ l ∈ S, ∑ k ∈ S, m l * m k / (1 + ((l : ℝ) - (k : ℝ)) ^ 2) ≤
      ∑ l ∈ S, ∑ k ∈ S, ((m l) ^ 2 / 2 + (m k) ^ 2 / 2) / (1 + ((l : ℝ) - (k : ℝ)) ^ 2) := by
    apply Finset.sum_le_sum; intro l _
    apply Finset.sum_le_sum; intro k _
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg (m l - m k)]
  refine hstep.trans ?_
  have hsplit : ∑ l ∈ S, ∑ k ∈ S, ((m l) ^ 2 / 2 + (m k) ^ 2 / 2) / (1 + ((l : ℝ) - (k : ℝ)) ^ 2) =
      ∑ l ∈ S, (m l) ^ 2 * (∑ k ∈ S, (1 : ℝ) / (1 + ((l : ℝ) - (k : ℝ)) ^ 2)) := by
    have h1 : ∀ l k : ℕ, ((m l) ^ 2 / 2 + (m k) ^ 2 / 2) / (1 + ((l : ℝ) - (k : ℝ)) ^ 2) =
        (m l) ^ 2 / 2 * (1 / (1 + ((l : ℝ) - (k : ℝ)) ^ 2)) +
        (m k) ^ 2 / 2 * (1 / (1 + ((l : ℝ) - (k : ℝ)) ^ 2)) := by
      intro l k; ring
    simp_rw [h1, Finset.sum_add_distrib]
    have hswap : ∑ l ∈ S, ∑ k ∈ S, (m k) ^ 2 / 2 * (1 / (1 + ((l : ℝ) - (k : ℝ)) ^ 2)) =
        ∑ l ∈ S, ∑ k ∈ S, (m l) ^ 2 / 2 * (1 / (1 + ((l : ℝ) - (k : ℝ)) ^ 2)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      apply Finset.sum_congr rfl; intro k _
      congr 3; ring
    rw [hswap, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro l _
    have h2 : ∀ x : ℕ, m l ^ 2 / 2 * (1 / (1 + ((l : ℝ) - (x : ℝ)) ^ 2)) +
        m l ^ 2 / 2 * (1 / (1 + ((l : ℝ) - (x : ℝ)) ^ 2)) =
        m l ^ 2 * (1 / (1 + ((l : ℝ) - (x : ℝ)) ^ 2)) := fun x => by ring
    rw [← Finset.sum_add_distrib]
    simp_rw [h2, ← Finset.mul_sum]
  rw [hsplit, Finset.mul_sum]
  apply Finset.sum_le_sum; intro l _
  have := mul_le_mul_of_nonneg_left (hcol l) (sq_nonneg (m l))
  linarith

end

end KcDeviation
