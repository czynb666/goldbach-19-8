import Goldbach19.FactorSupport
import Goldbach19.FactorTuples
import Goldbach19.DyadicBoxes

/-! # The variables and support of the selected product -/

namespace Goldbach19.Boxes

open ArithmeticFunction Finset HeathBrown
open scoped Classical

abbrev Part (j : ℕ) := Fin j ⊕ Fin (j-1) ⊕ Unit

variable {Y j n : ℕ}

theorem part_card (hj : 1 ≤ j) : Fintype.card (Part j) = 2*j := by
  simp only [Part,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
  omega

def level (s : Shape Y j) : Part j → ℕ
  | .inl i => (s.1 i).val
  | .inr (.inl i) => (s.2.1 i).val
  | .inr (.inr _) => s.2.2.val

noncomputable def atom (Y j : ℕ) : Part j → ArithmeticFunction ℝ
  | .inl _ => paperMoebius ⌊Real.sqrt Y⌋₊
  | .inr (.inl _) => zeta
  | .inr (.inr _) => log

def length (s : Shape Y j) : ℕ := ∏ i, 2^(level s i)

theorem length_pos (s : Shape Y j) : 0 < length s :=
  prod_pos fun _ _ => by positivity

theorem piece_eq_prod (s : Shape Y j) :
    piece Y j s = ∏ i : Part j, band (atom Y j i) (level s i) := by
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_unique (ι := Unit)]
  rw [piece,mul_assoc]
  rfl

/-- The raw coefficient formula. Terms outside a dyadic interval vanish
and the factors retain their signs. -/
theorem piece_eq_tuples (s : Shape Y j) (n : ℕ) :
    piece Y j s n = ∑ m ∈ factorTuples (Part j) n,
      ∏ i, band (atom Y j i) (level s i) (m i) := by
  rw [piece_eq_prod,prod_apply_eq_sum_factorTuples]

theorem piece_witness {s : Shape Y j} (hn : piece Y j s n ≠ 0) :
    ∃ m : Part j → ℕ, (∏ i, m i) = n ∧
      ∀ i, 2^(level s i) ≤ m i ∧ m i < 2 * 2^(level s i) ∧ atom Y j i (m i) ≠ 0 := by
  rw [piece_eq_prod] at hn
  obtain ⟨m,hm,h⟩ := prod_nonzero _ hn
  exact ⟨m,hm,fun i => band_mem (h i)⟩

theorem piece_support {s : Shape Y j} (hj : 1 ≤ j) (hn : piece Y j s n ≠ 0) :
    length s ≤ n ∧ n < 2^(2*j) * length s := by
  obtain ⟨m,hm,h⟩ := piece_witness hn
  have hp (i : Part j) : 0 < m i := lt_of_lt_of_le (by positivity) (h i).1
  have hh : n < ∏ i, 2 * 2^(level s i) := by
    rw [← hm]
    apply prod_lt_prod₀ (fun i _ => hp i) (fun i _ => (h i).2.1.le)
    exact ⟨Sum.inr (Sum.inr ()),mem_univ _,(h _).2.1⟩
  rw [prod_mul_distrib,prod_const,card_univ,part_card hj] at hh
  refine ⟨?_,hh⟩
  rw [← hm]
  exact prod_le_prod fun i _ => (h i).1

theorem restricted_width {s : Shape Y j} (hn : piece Y j s n ≠ 0) (i : Fin j) :
    ((2^(s.1 i).val : ℕ) : ℝ) ≤ (⌊Real.sqrt Y⌋₊:ℝ)^(1/16:ℝ) := by
  obtain ⟨m,_,h⟩ := piece_witness hn
  obtain ⟨hi,_,hμ⟩ := h (.inl i)
  change paperMoebius ⌊Real.sqrt Y⌋₊ (m (.inl i)) ≠ 0 at hμ
  rw [paperMoebius_apply (Nat.cast_nonneg _)] at hμ
  split at hμ
  · exact le_trans (Nat.cast_le.mpr hi) (by assumption)
  contradiction

end Goldbach19.Boxes
