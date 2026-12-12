import Goldbach19.PieceCoefficients

/-! # Splitting a dyadic product into arbitrary groups of factors -/

namespace Goldbach19.Boxes

open ArithmeticFunction Finset HeathBrown
open scoped Classical

variable {Y j n : ℕ}

def mass (s : Shape Y j) (A : Finset (Part j)) : ℕ := ∏ i ∈ A, 2^(level s i)

noncomputable def side (s : Shape Y j) (A : Finset (Part j)) : ArithmeticFunction ℝ :=
  ∏ i, if i ∈ A then band (atom Y j i) (level s i) else 1

theorem side_split (s : Shape Y j) (A : Finset (Part j)) :
    piece Y j s = side s A * side s Aᶜ := by
  rw [piece_eq_prod, side, side, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ A <;> simp [hi]

theorem side_support (s : Shape Y j) (A : Finset (Part j)) (hj : j ∈ Icc 1 40)
    (hn : side s A n ≠ 0) : mass s A ≤ n ∧ n ≤ 2^80 * mass s A := by
  unfold side at hn
  obtain ⟨m, hm, h⟩ := prod_nonzero _ hn
  let w (i : Part j) := if i ∈ A then 2^(level s i) else 1
  have hw : ∏ i, w i = mass s A := by
    unfold w mass
    rw [← prod_filter, filter_mem_eq_of_subset (subset_univ A)]
  have hb (i : Part j) : w i ≤ m i ∧ m i ≤ 2 * w i := by
    have hi := h i
    by_cases ha : i ∈ A
    · rw [ite_eq_left ha] at hi
      simp only [w, ite_eq_left ha]
      exact ⟨(band_mem hi).1, (band_mem hi).2.1.le⟩
    rw [ite_eq_right ha] at hi
    have hu : m i = 1 := Classical.byContradiction fun he => hi (one_apply_ne he)
    simp [w, ha, hu]
  rw [← hw, ← hm]
  refine ⟨prod_le_prod fun i _ => (hb i).1, ?_⟩
  apply (prod_le_prod fun i _ => (hb i).2).trans
  rw [prod_mul_distrib, prod_const, card_univ, part_card (mem_Icc.mp hj).1]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (by have := (mem_Icc.mp hj).2; omega))

private theorem side_factor (s : Shape Y j) (A : Finset (Part j)) (i : Part j) (k : ℕ)
    {M : ℝ} (hM : 1 ≤ M) (hl : i = .inr (.inr ()) → |Real.log k| ≤ M) :
    |(if i ∈ A then band (atom Y j i) (level s i) else 1) k| ≤ M := by
  have h0 : (0 : ℝ) ≤ M := one_pos.le.trans hM
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi]
    change |if Nat.log 2 k = level s i then atom Y j i k else 0| ≤ M
    split
    · rcases i with u | u
      · apply le_trans _ hM
        change |paperMoebius ⌊Real.sqrt Y⌋₊ k| ≤ 1
        rw [paperMoebius_apply (Nat.cast_nonneg _)]
        split
        · exact_mod_cast (abs_moebius_le_one (n := k))
        simp
      rcases u with u | ⟨⟩
      · apply le_trans _ hM
        change |(zeta : ArithmeticFunction ℝ) k| ≤ 1
        rw [natCoe_apply, zeta_apply]
        split <;> simp
      change |log k| ≤ M
      rw [log_apply]
      exact hl rfl
    simpa only [abs_zero] using h0
  rw [ite_eq_right hi, ArithmeticFunction.one_apply]
  split <;> simp [hM, h0]

private theorem side_tuple_dvd {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (hm : m ∈ factorTuples ι n) (i : ι) : m i ∈ n.divisors :=
  (Fintype.mem_piFinset.mp (mem_filter.mp hm).1) i

private theorem side_tuple_card (ι : Type*) [Fintype ι] (n : ℕ) :
    (factorTuples ι n).card ≤ n.divisors.card^(Fintype.card ι) := by
  unfold factorTuples
  apply (card_filter_le _ _).trans_eq
  rw [Fintype.card_piFinset, prod_const, card_univ]

/-- At most one entry in the tuple can contribute a logarithm. -/
private theorem side_tuple (s : Shape Y j) (A : Finset (Part j)) {m : Part j → ℕ}
    (hm : m ∈ factorTuples (Part j) n) :
    |∏ i, (if i ∈ A then band (atom Y j i) (level s i) else 1) (m i)| ≤
      1 + Real.log n := by
  let l : Part j := .inr (.inr ())
  have hd := side_tuple_dvd hm l
  have h1 : 1 ≤ (m l : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have h2 : 1 ≤ (n : ℝ) := h1.trans (Nat.cast_le.mpr (Nat.divisor_le hd))
  rw [abs_prod, ← prod_erase_mul _ _ (mem_univ l)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (prod_le_one₀ (fun _ _ => abs_nonneg _)
    (fun i hi => side_factor s A i (m i) le_rfl (fun he => ((mem_erase.mp hi).1 he).elim)))).trans
  refine side_factor s A l (m l) (le_add_of_nonneg_right (Real.log_nonneg h2)) (fun _ => ?_)
  rw [abs_of_nonneg (Real.log_nonneg h1)]
  exact (Real.log_le_log (by linarith) (Nat.cast_le.mpr (Nat.divisor_le hd))).trans
    (le_add_of_nonneg_left one_pos.le)

private theorem side_coefficient (s : Shape Y j) (A : Finset (Part j))
    (hj : j ∈ Icc 1 40) (hn : 0 < n) :
    |side s A n| ≤ (n.divisors.card : ℝ)^80 * (1 + Real.log n) := by
  have h1 : 1 ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show n.divisors.Nonempty from ⟨n, Nat.mem_divisors_self n hn.ne'⟩)
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hc : (factorTuples (Part j) n).card ≤ n.divisors.card^(2*j) := by
    simpa only [part_card (mem_Icc.mp hj).1] using side_tuple_card (Part j) n
  rw [side, prod_apply_eq_sum_factorTuples]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun m hm => side_tuple s A hm).trans
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans ?_) (by positivity)
  rw [Nat.cast_pow]
  exact pow_le_pow_right₀ h1 (by have := (mem_Icc.mp hj).2; omega)

theorem side_bound {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y j : ℕ) (s : Shape Y j) (A : Finset (Part j)), j ∈ Icc 1 40 →
      ∀ n ≤ Y, |side s A n| ≤ C * (Y:ℝ)^η := by
  have hd : 0 < η/2 := by positivity
  obtain ⟨C, hC, h⟩ := LinnikK3Outside.MinorDivisorBounds.divisor_card_pow_le_rpow
    (m := 80) (by norm_num) hd
  refine ⟨C*(1+1/(η/2)), by positivity, ?_⟩
  intro Y j s A hj n hn
  by_cases hp : n = 0
  · subst n
    rw [ArithmeticFunction.map_zero, abs_zero]
    positivity
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  have hp' : 0 < (n : ℝ) := by linarith
  have hl : 1 + Real.log n ≤ (n:ℝ)^(η/2) + (n:ℝ)^(η/2)/(η/2) :=
    add_le_add (Real.one_le_rpow hn1 hd.le) (Real.log_le_rpow_div hp'.le hd)
  apply (side_coefficient s A hj (Nat.pos_of_ne_zero hp)).trans
  apply (mul_le_mul (h n (Nat.pos_of_ne_zero hp)) hl
    (add_nonneg one_pos.le (Real.log_nonneg hn1)) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hp'.le (Nat.cast_le.mpr hn) hη.le) (by positivity))
  apply le_of_eq
  rw [show (n:ℝ)^η = (n:ℝ)^(η/2)*(n:ℝ)^(η/2) by rw [← Real.rpow_add hp']; congr 1; ring]
  ring


end Goldbach19.Boxes
