import Goldbach19.GroupSizes

/-! # Fibre sizes and coefficient bounds for screened products -/

namespace Goldbach19.Boxes

open ArithmeticFunction Finset HeathBrown
open scoped Classical

theorem screen_long_fibre (E : Finset (ℕ × ℕ)) (n : ℕ) (hn : 0 < n) :
    (E.filter fun m => m.1 * m.2 = n).card ≤ n.divisors.card := by
  calc
    _ ≤ n.divisorsAntidiagonal.card := by
      apply card_le_card
      intro m hm
      exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hm).2, hn.ne'⟩
    _ = _ := by rw [← Nat.map_div_right_divisors, card_map]

theorem screen_short_fibre (S : Finset (ℕ × ℕ × ℕ)) (w : ℕ × ℕ) (hw : 0 < w.2) :
    (S.filter fun s => (s.1, s.2.1 * s.2.2) = w).card ≤ w.2.divisors.card := by
  refine le_trans ?_ (screen_long_fibre (S.image Prod.snd) w.2 hw)
  apply card_le_card_of_injOn Prod.snd
  · intro s hs
    obtain ⟨hs, he⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_image_of_mem _ hs, congrArg Prod.snd he⟩
  · intro s hs t ht hst
    have he := (mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm
    exact Prod.ext (Prod.ext_iff.mp he).1 hst

variable {Y j : ℕ}

private theorem screen_factor (s : Shape Y j) (A : Finset (Part j)) (i : Part j) (k : ℕ)
    {M : ℝ} (hM : 1 ≤ M) (hl : i = .inr (.inr ()) → |Real.log k| ≤ M) :
    |(if i ∈ A then band (atom Y j i) (level s i) else 1) k| ≤ M := by
  have h0 : 0 ≤ M := zero_le_one.trans hM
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

private theorem screen_tuple_dvd {ι : Type*} [Fintype ι] {n : ℕ} {m : ι → ℕ}
    (hm : m ∈ factorTuples ι n) (i : ι) : m i ∈ n.divisors :=
  (Fintype.mem_piFinset.mp (mem_filter.mp hm).1) i

private theorem screen_tuple_card (ι : Type*) [Fintype ι] (n : ℕ) :
    (factorTuples ι n).card ≤ n.divisors.card^(Fintype.card ι) := by
  unfold factorTuples
  apply (card_filter_le _ _).trans_eq
  rw [Fintype.card_piFinset, prod_const, card_univ]

/-- Only the distinguished logarithmic factor can exceed one in absolute value. -/
private theorem screen_tuple (s : Shape Y j) (A : Finset (Part j)) {n : ℕ} {m : Part j → ℕ}
    (hm : m ∈ factorTuples (Part j) n) :
    |∏ i, (if i ∈ A then band (atom Y j i) (level s i) else 1) (m i)| ≤
      1 + Real.log n := by
  let l : Part j := .inr (.inr ())
  have hd := screen_tuple_dvd hm l
  have h1 : 1 ≤ (m l : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have hle : (m l : ℝ) ≤ n := Nat.cast_le.mpr (Nat.divisor_le hd)
  rw [abs_prod, ← prod_erase_mul _ _ (mem_univ l)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (prod_le_one₀ (fun _ _ => abs_nonneg _)
    (fun i hi => screen_factor s A i (m i) le_rfl (fun he => ((mem_erase.mp hi).1 he).elim)))).trans
  refine screen_factor s A l (m l) (le_add_of_nonneg_right (Real.log_nonneg (h1.trans hle)))
    (fun _ => ?_)
  rw [abs_of_nonneg (Real.log_nonneg h1)]
  exact (Real.log_le_log (zero_lt_one.trans_le h1) hle).trans (le_add_of_nonneg_left zero_le_one)

theorem screen_side_bound (s : Shape Y j) (A : Finset (Part j)) (hj : j ∈ Icc 1 40)
    {n : ℕ} (hn : 0 < n) :
    |side s A n| ≤ (n.divisors.card : ℝ)^80 * (1 + Real.log n) := by
  have h1 : 1 ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show n.divisors.Nonempty from ⟨n, Nat.mem_divisors_self n hn.ne'⟩)
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hc : (factorTuples (Part j) n).card ≤ n.divisors.card^(2*j) := by
    simpa only [part_card (mem_Icc.mp hj).1] using screen_tuple_card (Part j) n
  rw [side, prod_apply_eq_sum_factorTuples]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun m hm => screen_tuple s A hm).trans
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans ?_) (by positivity)
  rw [Nat.cast_pow]
  exact pow_le_pow_right₀ h1 (by have := (mem_Icc.mp hj).2; omega)

#print axioms screen_short_fibre
#print axioms screen_long_fibre
#print axioms screen_side_bound

end Goldbach19.Boxes
