import Goldbach19.SliceBlock

/-! # Separated weights for a split flat atom -/

namespace Goldbach19.Boxes

open ArithmeticFunction

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {k : ℕ} {c : Bool × ℕ}

/-- The two distinct flat atoms share at most one logarithm. -/
theorem screen_weights (hx : 0 < X) (hb : SliceBlock ψ X δ t J V P j s i l k c) :
    ∃ a b : Bool → ℕ → ℂ,
      (∀ x y : ℕ, 0 < x → 0 < y → (atom (4*X) j i (x*y) : ℂ) =
        a false x * b false y + a true x * b true y) ∧
      (∀ (e : Bool) (x z : ℕ), 1 ≤ x → x ≤ 4*X → 1 ≤ z → z ≤ 4*X →
        ‖a e x * (atom (4*X) j l z : ℂ)‖ ≤ 1 + Real.log (4*(X:ℝ))) ∧
      ∀ (e : Bool) (y : ℕ), 1 ≤ y → y ≤ 4*X → ‖b e y‖ ≤ 1 + Real.log (4*(X:ℝ)) := by
  have h4 : 1 ≤ 4*(X:ℝ) := by exact_mod_cast (show 1 ≤ 4*X by omega)
  have h1 : 1 ≤ 1 + Real.log (4*(X:ℝ)) := le_add_of_nonneg_right (Real.log_nonneg h4)
  have hone : ‖(1:ℂ)‖ ≤ 1 + Real.log (4*(X:ℝ)) := by rwa [norm_one]
  have hlog (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 4*X) :
      ‖(Real.log n : ℂ)‖ ≤ 1 + Real.log (4*(X:ℝ)) := by
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hu' : (n:ℝ) ≤ 4*X := by exact_mod_cast hu
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn')]
    exact (Real.log_le_log (zero_lt_one.trans_le hn') hu').trans (le_add_of_nonneg_left zero_le_one)
  have hzeta (u : Fin (j-1)) (n : ℕ) (hn : 0 < n) :
      (atom (4*X) j (.inr (.inl u)) n : ℂ) = 1 := by
    rw [atom, natCoe_apply, zeta_apply_ne hn.ne', Nat.cast_one, Complex.ofReal_one]
  obtain ⟨p,rfl⟩ := hb.five.flat i hb.left
  obtain ⟨q,rfl⟩ := hb.five.flat l hb.right
  rcases p with p | ⟨⟩
  · refine ⟨fun _ _ => 1, fun e _ => if e then 0 else 1, ?_, ?_, ?_⟩
    · intro x y hx' hy
      rw [hzeta p _ (Nat.mul_pos hx' hy)]
      simp
    · intro _ _ z _ _ hz hu
      rw [one_mul]
      rcases q with q | ⟨⟩
      · rw [hzeta q z hz]
        exact hone
      rw [atom, log_apply]
      exact hlog z hz hu
    · intro e _ _ _
      cases e
      · exact hone
      change ‖(0:ℂ)‖ ≤ _
      rw [norm_zero]
      exact zero_le_one.trans h1
  rcases q with q | ⟨⟩
  · refine ⟨fun e x => if e then 1 else (Real.log x : ℂ),
      fun e y => if e then (Real.log y : ℂ) else 1, ?_, ?_, ?_⟩
    · intro x y hx' hy
      rw [atom, log_apply, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
        Complex.ofReal_add]
      simp
    · intro e x z hx' hu hz _
      rw [hzeta q z hz, mul_one]
      cases e
      · exact hlog x hx' hu
      exact hone
    · intro e y hy hu
      cases e
      · exact hone
      exact hlog y hy hu
  exact (hb.distinct rfl).elim

#print axioms screen_weights

end Goldbach19.Boxes
