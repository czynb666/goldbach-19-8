import Goldbach19.ScreenAtom
import Goldbach19.ScreenWeights

/-! # Selecting weights for a complete signed slice -/

namespace Goldbach19.Boxes.SliceScreen

variable {ψ : ℝ → ℝ} {X j k : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {c : Bool × ℕ} {T D : ℝ}

set_option maxRecDepth 4096 in
/-- Choose a single pair of weights after summing the entire signed slice. -/
theorem select_test (hx : 0 < X) (hb : SliceBlock ψ X δ t J V P j s i l k c)
    (f : (ℕ → ℂ) → (ℕ → ℂ) → ℂ)
    (he : ∀ a b : Bool → ℕ → ℂ,
      (∀ x y : ℕ, 0 < x → 0 < y → (atom (4*X) j i (x*y):ℂ) =
        a false x * b false y + a true x * b true y) →
      slicePairing ψ X t J s i (2^k) c = f (a false) (b false) + f (a true) (b true)) :
    ∃ a b : ℕ → ℂ,
      (∀ x z : ℕ, 1 ≤ x → x ≤ 4*X → 1 ≤ z → z ≤ 4*X →
        ‖a x * (atom (4*X) j l z : ℂ)‖ ≤ 1 + Real.log (4*(X:ℝ))) ∧
      (∀ y : ℕ, 1 ≤ y → y ≤ 4*X → ‖b y‖ ≤ 1 + Real.log (4*(X:ℝ))) ∧
      (J.card:ℝ)*V ≤ 4*(depth (4*X):ℝ)*loss (4*X)*‖f a b‖ := by
  obtain ⟨a,b,hab,ha,hb'⟩ := screen_weights hx hb
  let g (e : Bool) := f (a e) (b e)
  obtain ⟨e,h⟩ : ∃ e, ‖g false‖ + ‖g true‖ ≤ 2*‖g e‖ := by
    rcases le_total ‖g false‖ ‖g true‖ with h | h
    · exact ⟨true, by rw [two_mul]; exact add_le_add h le_rfl⟩
    · exact ⟨false, by rw [two_mul]; exact add_le_add le_rfl h⟩
  refine ⟨a e,b e,ha e,hb' e,hb.large.trans ?_⟩
  rw [he a b hab]
  have hl := loss_pos (4*X)
  calc
    _ ≤ 2*(depth (4*X):ℝ)*loss (4*X)*(2*‖g e‖) :=
      mul_le_mul_of_nonneg_left ((norm_add_le (g false) (g true)).trans h) (by positivity)
    _ = 4*(depth (4*X):ℝ)*loss (4*X)*‖g e‖ := by ring

end Goldbach19.Boxes.SliceScreen
