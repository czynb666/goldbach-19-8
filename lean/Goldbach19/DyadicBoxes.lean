import Goldbach19.HeathBrown

/-! # Dyadic products on the original Heath-Brown range

Every factor is restricted independently. Arithmetic-function products
are Dirichlet convolutions. The restrictions do not change the weight
applied later to the product of all the variables.
-/

namespace Goldbach19.Boxes

open ArithmeticFunction Finset HeathBrown

def depth (Y : ℕ) : ℕ := Nat.log 2 Y + 1

noncomputable def band (f : ArithmeticFunction ℝ) (b : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if Nat.log 2 n = b then f n else 0, by simp⟩

theorem band_mem {f : ArithmeticFunction ℝ} {b n : ℕ} (h : band f b n ≠ 0) :
    2^b ≤ n ∧ n < 2 * 2^b ∧ f n ≠ 0 := by
  have hn : n ≠ 0 := by intro he; simp [he] at h
  change (if Nat.log 2 n = b then f n else 0) ≠ 0 at h
  split at h
  · subst b
    exact ⟨Nat.pow_log_le_self 2 hn,by
      rw [mul_comm,← pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide) n,h⟩
  contradiction

variable {Y n j : ℕ}

private noncomputable def cover (Y : ℕ) (f : ArithmeticFunction ℝ) :=
  ∑ i : Fin (depth Y), band f i.val

private theorem cover_apply (hn : n ≤ Y) (f : ArithmeticFunction ℝ) :
    cover Y f n = f n := by
  let a : Fin (depth Y) := ⟨Nat.log 2 n,Nat.lt_succ_of_le (Nat.log_mono_right hn)⟩
  unfold cover
  rw [sum_apply,sum_eq_single a]
  · change (if Nat.log 2 n = a.val then f n else 0) = f n
    exact ite_eq_left rfl
  · intro b _ hb
    exact ite_eq_right fun h => hb (Fin.ext h.symm)
  exact fun h => (h (mem_univ a)).elim

private theorem same_mul {f f' g g' : ArithmeticFunction ℝ}
    (hf : ∀ n ≤ Y, f n = f' n) (hg : ∀ n ≤ Y, g n = g' n) :
    ∀ n ≤ Y, (f*g) n = (f'*g') n := by
  intro n hn
  rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨he,hp⟩ := Nat.mem_divisorsAntidiagonal.mp hd
  have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hp) (show d.1 ∣ n from ⟨_,he.symm⟩)
  have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hp) (show d.2 ∣ n from ⟨_,by rw [mul_comm,he]⟩)
  rw [hf _ (h1.trans hn),hg _ (h2.trans hn)]

private theorem cover_pow (Y k : ℕ) (f : ArithmeticFunction ℝ) :
    ∀ n ≤ Y, (cover Y f ^ k) n = (f ^ k) n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact same_mul ih (fun _ h => cover_apply h _)

/-- One band for each of the j restricted Möbius factors, j-1 copies
of the constant function on positive integers, and the logarithm. -/
abbrev Shape (Y j : ℕ) :=
  (Fin j → Fin (depth Y)) × (Fin (j-1) → Fin (depth Y)) × Fin (depth Y)

noncomputable def piece (Y j : ℕ) (s : Shape Y j) : ArithmeticFunction ℝ :=
  (∏ i, band (paperMoebius ⌊Real.sqrt Y⌋₊) (s.1 i).val) *
    (∏ i, band (zeta : ArithmeticFunction ℝ) (s.2.1 i).val) * band log s.2.2.val

theorem shape_card (Y : ℕ) (hj : 1 ≤ j) :
    Fintype.card (Shape Y j) = depth Y ^ (2*j) := by
  simp only [Shape,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rw [← pow_succ,← pow_add,show j + (j-1+1) = 2*j by omega]

private theorem piece_sum (hn : n ≤ Y) (j : ℕ) :
    ∑ s : Shape Y j, piece Y j s n =
      (paperMoebius ⌊Real.sqrt Y⌋₊ ^ j * (zeta : ArithmeticFunction ℝ) ^ (j-1) * log) n := by
  let f := paperMoebius ⌊Real.sqrt Y⌋₊
  let g := (zeta : ArithmeticFunction ℝ)
  have h := same_mul (same_mul (cover_pow Y j f) (cover_pow Y (j-1) g))
    (fun _ h => cover_apply h log) n hn
  refine Eq.trans ?_ h
  unfold cover
  rw [Fintype.sum_pow,Fintype.sum_pow]
  simp only [Fintype.sum_prod_type, piece, f, g, ← sum_apply, ← mul_sum, ← sum_mul]

noncomputable def scalar (j : ℕ) : ℝ := (-1 : ℝ) ^ (j-1) * (Nat.choose 40 j : ℝ)

/-- Exact expansion at every integer through the scale, including the endpoint. -/
theorem expand (hy : 16 ≤ Y) (hn : n ≤ Y) :
    vonMangoldt n = ∑ j ∈ Icc 1 40, scalar j * ∑ s : Shape Y j, piece Y j s n := by
  rw [identity_forty (Y := (Y:ℝ)) (by exact_mod_cast hy) (by exact_mod_cast hn)]
  exact sum_congr rfl fun j _ => by rw [piece_sum hn]; rfl

end Goldbach19.Boxes
