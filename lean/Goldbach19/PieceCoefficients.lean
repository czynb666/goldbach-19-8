import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.MinorDivisorBounds
import Goldbach19.SelectPiece

/-! # A uniform coefficient bound for the selected products -/

namespace Goldbach19.Boxes

open ArithmeticFunction Finset HeathBrown
open scoped Classical

variable {Y j n : ℕ}

private theorem band_abs (f : ArithmeticFunction ℝ) (b n : ℕ) :
    |band f b n| ≤ |f n| := by
  change |if Nat.log 2 n = b then f n else 0| ≤ _
  split
  · exact le_rfl
  rw [abs_zero]
  exact abs_nonneg _

private theorem mu_abs (Q : ℝ) (hQ : 0 ≤ Q) (n : ℕ) : |paperMoebius Q n| ≤ 1 := by
  rw [paperMoebius_apply hQ]
  split
  · exact_mod_cast (abs_moebius_le_one (n := n))
  simp

private theorem zeta_abs (n : ℕ) : |(zeta : ArithmeticFunction ℝ) n| ≤ 1 := by
  rw [natCoe_apply,zeta_apply]
  split <;> simp

private theorem tuple_dvd {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (hm : m ∈ factorTuples ι n) (i : ι) : m i ∈ n.divisors :=
  (Fintype.mem_piFinset.mp (mem_filter.mp hm).1) i

private theorem tuple_card (ι : Type*) [Fintype ι] (n : ℕ) :
    (factorTuples ι n).card ≤ n.divisors.card^(Fintype.card ι) := by
  unfold factorTuples
  apply (card_filter_le _ _).trans_eq
  rw [Fintype.card_piFinset,prod_const,card_univ]

private theorem tuple_abs (s : Shape Y j) (m : Part j → ℕ)
    (hm : m ∈ factorTuples (Part j) n) :
    |∏ i, band (atom Y j i) (level s i) (m i)| ≤ Real.log n := by
  rw [abs_prod]
  apply (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ =>
    band_abs (atom Y j i) (level s i) (m i))).trans
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_unique (ι := Unit)]
  let i : Part j := .inr (.inr ())
  have hd : m i ∈ n.divisors := tuple_dvd hm i
  have h1 : 1 ≤ (m i : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have hl : |atom Y j i (m i)| ≤ Real.log n := by
    change |log (m i)| ≤ _
    rw [log_apply,abs_of_nonneg (Real.log_nonneg h1)]
    exact Real.log_le_log (by linarith) (Nat.cast_le.mpr (Nat.divisor_le hd))
  apply le_trans _ hl
  apply (mul_le_of_le_one_left (by positivity) _).trans
  · apply mul_le_of_le_one_left (abs_nonneg _)
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => zeta_abs _)
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => mu_abs _ (Nat.cast_nonneg _) _)

theorem piece_coefficient (s : Shape Y j) (hj : j ∈ Icc 1 40) (hn : 0 < n) :
    |piece Y j s n| ≤ (n.divisors.card:ℝ)^80 * Real.log n := by
  have h1 : 1 ≤ (n.divisors.card:ℝ) := by
    exact_mod_cast card_pos.mpr (show n.divisors.Nonempty from ⟨n,Nat.mem_divisors_self n hn.ne'⟩)
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hc : (factorTuples (Part j) n).card ≤ n.divisors.card^(2*j) := by
    simpa only [part_card (mem_Icc.mp hj).1] using tuple_card (Part j) n
  rw [piece_eq_tuples]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun m hm => tuple_abs s m hm).trans
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans ?_) hl
  rw [Nat.cast_pow]
  exact pow_le_pow_right₀ h1 (by have := (mem_Icc.mp hj).2; omega)

theorem coefficient_bound {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y j : ℕ) (s : Shape Y j), j ∈ Icc 1 40 →
      ∀ n ≤ Y, |piece Y j s n| ≤ C * (Y:ℝ)^η := by
  have hd : 0 < η/2 := by positivity
  obtain ⟨C,hC,h⟩ := LinnikK3Outside.MinorDivisorBounds.divisor_card_pow_le_rpow
    (m := 80) (by norm_num) hd
  refine ⟨C/(η/2),by positivity,?_⟩
  intro Y j s hj n hn
  by_cases hz : n = 0
  · rw [hz,ArithmeticFunction.map_zero,abs_zero]
    positivity
  have hp := Nat.pos_of_ne_zero hz
  have hp' : 0 < (n:ℝ) := by positivity
  have hl := Real.log_le_rpow_div hp'.le hd
  apply (piece_coefficient s hj hp).trans
  apply (mul_le_mul (h n hp) hl (Real.log_nonneg (by exact_mod_cast hp)) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hp'.le (Nat.cast_le.mpr hn) hη.le) (by positivity : 0 ≤ C/(η/2)))
  apply le_of_eq
  rw [show (n:ℝ)^η = (n:ℝ)^(η/2)*(n:ℝ)^(η/2) by rw [← Real.rpow_add hp'];congr 1;ring]
  ring

/-- Replace the chosen factor by the convolution identity, on the same index set. -/
noncomputable def other (s : Shape Y j) (i a : Part j) : ArithmeticFunction ℝ :=
  if a = i then 1 else band (atom Y j a) (level s a)

noncomputable def rest (s : Shape Y j) (i : Part j) : ArithmeticFunction ℝ :=
  ∏ a, other s i a

theorem split_piece (s : Shape Y j) (i : Part j) :
    piece Y j s = band (atom Y j i) (level s i) * rest s i := by
  rw [piece_eq_prod,rest,← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase univ (other s i) (mem_univ i)]
  have h : other s i i = 1 := by simp [other]
  rw [h,one_mul]
  congr 1
  apply prod_congr rfl
  exact fun a ha => by simp only [other,ite_eq_right (mem_erase.mp ha).1]

theorem rest_support (s : Shape Y j) (i : Part j) (hj : j ∈ Icc 1 40)
    (hn : rest s i n ≠ 0) :
    n * 2^(level s i) ≤ 2^80 * length s := by
  obtain ⟨m,hm,h⟩ := prod_nonzero (other s i) hn
  let w (a : Part j) := if a = i then 2^(level s i) else 1
  have hw : ∏ a, w a = 2^(level s i) := by simp [w]
  have hu (a) (_ : a ∈ (univ : Finset (Part j))) :
      m a * w a ≤ 2 * 2^(level s a) := by
    by_cases ha : a = i
    · subst a
      have hi := h i
      have hm1 : m i = 1 := by
        by_contra he
        simp [other,he] at hi
      simp [w,hm1]
    · have hi : band (atom Y j a) (level s a) (m a) ≠ 0 := by
        simpa only [other,ite_eq_right ha] using h a
      simpa [w,ha] using (band_mem hi).2.1.le
  have hh := prod_le_prod hu
  rw [prod_mul_distrib,hm,hw,prod_mul_distrib,prod_const,card_univ,
    part_card (mem_Icc.mp hj).1] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (by have := (mem_Icc.mp hj).2; omega)))

private theorem other_bound (s : Shape Y j) (i a : Part j) (k : ℕ)
    (ha : a ≠ .inr (.inr ())) :
    |other s i a k| ≤ 1 := by
  by_cases h : a = i
  · simp only [other,ite_eq_left h,ArithmeticFunction.one_apply]
    split <;> norm_num
  simp only [other,ite_eq_right h]
  apply (band_abs _ _ _).trans
  rcases a with u|u
  · exact mu_abs _ (Nat.cast_nonneg _) _
  rcases u with u|⟨⟩
  · exact zeta_abs _
  exact (ha rfl).elim

private theorem rest_tuple (s : Shape Y j) (i : Part j)
    {m : Part j → ℕ} (hm : m ∈ factorTuples (Part j) n) :
    |∏ a, other s i a (m a)| ≤ 1 + Real.log n := by
  let l : Part j := .inr (.inr ())
  have hd := tuple_dvd hm l
  have h1 : 1 ≤ (m l:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have h2 : 1 ≤ (n:ℝ) := h1.trans (Nat.cast_le.mpr (Nat.divisor_le hd))
  rw [abs_prod, ← prod_erase_mul _ _ (mem_univ l)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (prod_le_one₀
    (fun _ _ => abs_nonneg _) (fun a ha => other_bound s i a (m a) (mem_erase.mp ha).1))).trans
  by_cases hl : l = i
  · simp only [other,ite_eq_left hl,ArithmeticFunction.one_apply]
    have hh := Real.log_nonneg h2
    split <;> simp <;> linarith
  simp only [other,ite_eq_right hl]
  apply (band_abs _ _ _).trans
  change |log (m l)| ≤ _
  rw [log_apply, abs_of_nonneg (Real.log_nonneg h1)]
  exact (Real.log_le_log (by linarith) (Nat.cast_le.mpr (Nat.divisor_le hd))).trans
    (le_add_of_nonneg_left one_pos.le)

theorem rest_coefficient (s : Shape Y j) (i : Part j) (hj : j ∈ Icc 1 40) (hn : 0 < n) :
    |rest s i n| ≤ (n.divisors.card:ℝ)^80 * (1 + Real.log n) := by
  have h1 : 1 ≤ (n.divisors.card:ℝ) := by
    exact_mod_cast card_pos.mpr (show n.divisors.Nonempty from ⟨n,Nat.mem_divisors_self n hn.ne'⟩)
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hc : (factorTuples (Part j) n).card ≤ n.divisors.card^(2*j) := by
    simpa only [part_card (mem_Icc.mp hj).1] using tuple_card (Part j) n
  rw [rest,prod_apply_eq_sum_factorTuples]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun m hm => rest_tuple s i hm).trans
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans ?_) (by positivity)
  rw [Nat.cast_pow]
  exact pow_le_pow_right₀ h1 (by have := (mem_Icc.mp hj).2; omega)

theorem rest_bound {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y j : ℕ) (s : Shape Y j) (i : Part j), j ∈ Icc 1 40 →
      ∀ n ≤ Y, |rest s i n| ≤ C * (Y:ℝ)^η := by
  have hd : 0 < η/2 := by positivity
  obtain ⟨C,hC,h⟩ := LinnikK3Outside.MinorDivisorBounds.divisor_card_pow_le_rpow
    (m := 80) (by norm_num) hd
  refine ⟨C*(1+1/(η/2)),by positivity,?_⟩
  intro Y j s i hj n hn
  by_cases hp : n = 0
  · subst n
    rw [ArithmeticFunction.map_zero,abs_zero]
    positivity
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  have hp' : 0 < (n:ℝ) := by linarith
  have hl : 1 + Real.log n ≤ (n:ℝ)^(η/2) + (n:ℝ)^(η/2)/(η/2) :=
    add_le_add (Real.one_le_rpow hn1 hd.le) (Real.log_le_rpow_div hp'.le hd)
  apply (rest_coefficient s i hj (Nat.pos_of_ne_zero hp)).trans
  apply (mul_le_mul (h n (Nat.pos_of_ne_zero hp)) hl
    (add_nonneg one_pos.le (Real.log_nonneg hn1)) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hp'.le (Nat.cast_le.mpr hn) hη.le) (by positivity))
  apply le_of_eq
  rw [show (n:ℝ)^η = (n:ℝ)^(η/2)*(n:ℝ)^(η/2) by rw [← Real.rpow_add hp'];congr 1;ring]
  ring

end Goldbach19.Boxes
