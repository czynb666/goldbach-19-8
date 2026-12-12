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

end Goldbach19.Boxes
