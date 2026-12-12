import Goldbach19.CapSum
import Goldbach19.FlatAbel
import Goldbach19.Rectangle
import Goldbach19.PieceCoefficients

/-! # A flat variable, with the cutoff on the original product -/

namespace Goldbach19.Boxes

open ArithmeticFunction GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Multiplier

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X Y j m r : ℕ}

abbrev FlatIndex (j : ℕ) := Fin (j-1) ⊕ Unit

def width (s : Shape Y j) (i : Part j) : ℕ := 2^(level s i)

theorem width_pos (s : Shape Y j) (i : Part j) : 0 < width s i := by
  unfold width
  positivity

theorem width_le (s : Shape Y j) (i : Part j) : width s i ≤ length s := by
  unfold length
  rw [← mul_prod_erase _ _ (mem_univ i)]
  apply Nat.le_mul_of_pos_right
  exact prod_pos (fun _ _ => by positivity)

private theorem factor_phase (x : AddCircle (1:ℝ)) (k m : ℕ) :
    fourier ((k*m:ℕ):ℤ) x = (fourier 1 (m • x))^k := by
  rw [fourier_apply,fourier_one,natCast_zsmul,mul_smul,toCircle_nsmul,Circle.coe_pow]

private noncomputable def smooth (ψ : ℝ → ℝ) (X m k : ℕ) : ℝ :=
  ψ ((k:ℝ)*m/(4*X))

private theorem smooth_bounds (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (X m : ℕ) :
    Antitone (smooth ψ X m) ∧ (∀ k, 0 ≤ smooth ψ X m k) ∧ (∀ k, smooth ψ X m k ≤ 1) := by
  have hp (k : ℕ) : 0 ≤ (k:ℝ)*m/(4*X) := by positivity
  unfold smooth
  refine ⟨fun i j h => hm (hp i) (hp j) (by gcongr),?_,?_⟩
  · intro k
    rcases le_total 1 ((k:ℝ)*m/(4*X)) with h|h
    · exact (hψ.zero _ h).ge
    exact (hψ.zero 1 le_rfl).ge.trans (hm (hp k) (by norm_num : (1:ℝ) ∈ Set.Ici 0) h)
  · intro k
    exact (hm (by simp : (0:ℝ) ∈ Set.Ici 0) (hp k) (hp k)).trans_eq
      (hψ.one 0 le_rfl (by norm_num))

private theorem band_value {k : ℕ} (f : ArithmeticFunction ℝ)
    (hk : k ∈ Ico (2^r) (2*2^r)) : band f r k = f k := by
  have h := mem_Ico.mp hk
  have he : Nat.log 2 k = r :=
    Nat.log_eq_of_pow_le_of_lt_pow h.1 (by rw [pow_succ,mul_comm];exact h.2)
  change (if Nat.log 2 k = r then f k else 0) = _
  rw [ite_eq_left he]

noncomputable def logCost (Y : ℕ) : ℝ := 1 + Real.log (2*(Y:ℝ))

theorem logCost_pos (hy : 0 < Y) : 0 < logCost Y := by
  have h : 1 ≤ (Y:ℝ) := by exact_mod_cast hy
  exact add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg (by linarith))

private theorem flat_values (hy : 0 < Y) (i : FlatIndex j) :
    Monotone (atom Y j (.inr i) : ℕ → ℝ) ∧
    (∀ k, 0 ≤ atom Y j (.inr i) k) ∧
    ∀ k : ℕ, k < 2*Y → atom Y j (.inr i) k ≤ logCost Y := by
  have h1 : 1 ≤ (Y:ℝ) := by exact_mod_cast hy
  have hl : 0 ≤ Real.log (2*(Y:ℝ)) := Real.log_nonneg (by linarith)
  rcases i with i|⟨⟩
  · change Monotone (⇑(zeta : ArithmeticFunction ℝ)) ∧ (∀ k, 0 ≤ (zeta : ArithmeticFunction ℝ) k) ∧
      ∀ k : ℕ, k < 2*Y → (zeta : ArithmeticFunction ℝ) k ≤ logCost Y
    simp only [Monotone,natCoe_apply,zeta_apply,logCost]
    push_cast
    refine ⟨?_,?_,?_⟩
    · intro a b hab
      split_ifs <;> norm_num
      omega
    · intro k
      split <;> norm_num
    · intro k _
      split <;> linarith
  change Monotone (⇑log) ∧ (∀ k, 0 ≤ log k) ∧ ∀ k : ℕ, k < 2*Y → log k ≤ logCost Y
  have hp (k : ℕ) : 0 ≤ log k := by
    by_cases hk : k = 0
    · simp [hk]
    rw [log_apply]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)
  refine ⟨?_,hp,?_⟩
  · intro a b hab
    by_cases h : a = 0
    · simpa [h] using hp b
    rw [log_apply,log_apply]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hab)
  intro k hk
  by_cases h : k = 0
  · simpa [h] using (logCost_pos hy).le
  rw [log_apply,logCost]
  exact (Real.log_le_log (by positivity) (show (k:ℝ) ≤ 2*Y by exact_mod_cast hk.le)).trans
    (le_add_of_nonneg_left one_pos.le)

theorem flat_atom (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (hp : 0 < m) (i : FlatIndex j)
    (hr : 2^r ≤ 4*X) (x : AddCircle (1:ℝ)) :
    ‖∑ k ∈ Ico (2^r) (2*2^r), (band (atom (4*X) j (.inr i)) r k:ℂ) *
      (weights ψ X (k*m) * fourier ((k*m:ℕ):ℤ) x)‖ ≤
      logCost (4*X) * cap (2^r) (m • x) := by
  obtain ⟨ha,ha0,ha1⟩ := smooth_bounds hψ hm X m
  have hy : 0 < 4*X := by positivity
  obtain ⟨hb,hb0,hb1⟩ := flat_values hy i
  have hw : 0 < (2:ℕ)^r := by positivity
  have hu (k : ℕ) (hk : k ∈ Ico (2^r) (2*2^r)) :
      atom (4*X) j (.inr i) k ≤ logCost (4*X) :=
    hb1 k ((mem_Ico.mp hk).2.trans_le (Nat.mul_le_mul_left 2 hr))
  have hh := flat_abel hw (fun k => (fourier 1 (m • x))^k) _ _
    (logCost_pos hy).le (cap_nonneg (by positivity : 0 < (2:ℝ)^r) (m • x))
    ha hb ha0 ha1 hb0 hu (fun l u hl hr hu => by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using partial_sum hw hl hr hu (m • x))
  apply le_trans _ hh
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro k hk
  have hkp := (hw.trans_le (mem_Ico.mp hk).1).ne'
  rw [band_value _ hk,factor_phase,weights,ite_eq_right (mul_ne_zero hkp hp.ne'),Nat.cast_mul]
  simp [smooth,mul_assoc]

end Goldbach19.Boxes
