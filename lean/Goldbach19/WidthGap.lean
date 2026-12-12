import Goldbach19.NarrowCount
import Goldbach19.GroupTest

/-! # A gap for every subset of factors

At interval scale X set T=(4X)^(1/8). Every product of widths up to T³
has fourth power below the width product of the whole box, unless the
target already holds. In particular one can freely adjoin small atoms. -/

namespace Goldbach19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j}

noncomputable def threshold (X : ℕ) : ℝ := (4*(X:ℝ))^(1/8:ℝ)

theorem threshold_bounds (hx : 0 < X) :
    1 ≤ threshold X ∧ (threshold X)^8 = 4*(X:ℝ) ∧
      (X:ℝ)^(1/8:ℝ) ≤ threshold X ∧
      (threshold X)^3 ≤ 2*(X:ℝ)^(3/8:ℝ) := by
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hp : 0 ≤ 4*(X:ℝ) := by positivity
  unfold threshold
  refine ⟨Real.one_le_rpow (by linarith) (by norm_num),?_,
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num),?_⟩
  · rw [← Real.rpow_mul_natCast hp,show (1/8:ℝ)*(↑(8:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
  rw [← Real.rpow_mul_natCast hp,show (1/8:ℝ)*(↑(3:ℕ):ℝ) = 3/8 by norm_num,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
    (by norm_num : (3/8:ℝ) ≤ 1/2)).trans
  rw [← Real.sqrt_eq_rpow]
  norm_num

theorem atom_widths (hx : 0 < X) (hb : NarrowBlock ψ X δ t J V P j s) :
    (∀ i : Part j, (width s i:ℝ) ≤ (threshold X)^3) ∧
    (∀ i : Fin j, (width s (.inl i):ℝ) ≤ threshold X) := by
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  obtain ⟨ht,_,hs,_⟩ := threshold_bounds hx
  have hshort (i : Fin j) : (width s (.inl i):ℝ) ≤ threshold X :=
    (hb.short i).trans ((Real.rpow_le_rpow_of_exponent_le hx' (by norm_num : (1/24:ℝ) ≤ 1/8)).trans hs)
  refine ⟨?_,hshort⟩
  rintro (i|i)
  · exact (hshort i).trans (le_self_pow₀ ht (by decide))
  apply (hb.narrow i).le.trans
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hs 3)
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (X:ℝ))]
  exact Real.rpow_le_rpow_of_exponent_le hx' (by norm_num)

theorem real_mass {Y : ℕ} (s : Shape Y j) (A : Finset (Part j)) :
    (∏ i ∈ A, (width s i:ℝ)) = (mass s A:ℝ) := by
  rw [← Nat.cast_prod]
  rfl

def WidthGap (s : Shape (4*X) j) : Prop :=
  ∀ A : Finset (Part j), (mass s A:ℝ) ≤ (threshold X)^3 →
    (mass s A:ℝ)^4 < (length s:ℝ)

theorem gap_eventually (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ t J V P j (s : Shape (4*X) j),
      ProductBlock ψ X δ t J V P j s →
      (J.card:ℝ)*V^4 ≤ (X:ℝ)*(X:ℝ)^(19/8+δ) ∨ WidthGap s := by
  obtain ⟨N,hN⟩ := group_eventually hψ hm hd
  refine ⟨max 1 N,?_⟩
  intro X hX t J V P j s hb
  by_cases h : WidthGap s
  · exact .inr h
  unfold WidthGap at h
  push Not at h
  obtain ⟨A,h1,h2⟩ := h
  exact .inl (hN X (by omega) t J V P j s hb A h2
    (h1.trans (threshold_bounds (show 0 < X by omega)).2.2.2))

end Goldbach19.Boxes
