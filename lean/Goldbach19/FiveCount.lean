import Goldbach19.FiveBlock
import Goldbach19.AtomRemainder

/-! # The remaining count on five large individual factors -/

namespace Goldbach19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j}

/-- The product of all remaining widths, including those of every restricted
Möbius factor, is less than the sixteenth root of the total width product. -/
theorem residue_bounds (hx : 0 < X) (hd : 0 < δ) (hb : FiveBlock ψ X δ t J V P j s) :
    (residueMass s:ℝ)^16 < length s ∧
      (residueMass s:ℝ)^2 * (threshold X)^15 < (length s:ℝ)^2 ∧
      ∀ i ∈ bigAtoms s, (threshold X)^12 * (residueMass s:ℝ) <
        (width s i:ℝ)^3 * length s := by
  have hr : 1 ≤ (residueMass s:ℝ) := by
    unfold residueMass
    exact_mod_cast mass_pos s (bigAtoms s)ᶜ
  have he : (∏ i ∈ bigAtoms s, (width s i:ℝ)) * residueMass s = length s := by
    rw [real_mass,← Nat.cast_mul]
    exact congrArg (Nat.cast (R := ℝ)) (mass_split s _)
  exact atom_remainder (bigAtoms s) (fun i => (width s i:ℝ)) hb.number
    (fun i _ => by exact_mod_cast width_pos s i) (length_gt_one hx hd hb.narrow.flat.product)
      (threshold_bounds hx).1 hr he hb.small hb.pair

def FiveCount (ψ : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ t J V P j (s : Shape (4*X) j), FiveBlock ψ X δ t J V P j s →
      (J.card:ℝ) * V^4 ≤ K * (4*(X:ℝ)) * (X:ℝ)^(19/8 + δ)

theorem narrow_alternative (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ t J V P j (s : Shape (4*X) j),
      NarrowBlock ψ X δ t J V P j s →
      (J.card:ℝ)*V^4 ≤ (X:ℝ)*(X:ℝ)^(19/8+δ) ∨ FiveBlock ψ X δ t J V P j s := by
  obtain ⟨N,hN⟩ := gap_eventually hψ hm hd
  refine ⟨max 1 N,?_⟩
  intro X hX t J V P j s hb
  exact (hN X (by omega) t J V P j s hb.flat.product).imp_right
    (five_of_gap (by omega) hd hb)

theorem narrow_iff_five (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hd : 0 < δ) :
    NarrowCount ψ δ ↔ FiveCount ψ δ := by
  constructor
  · rintro ⟨K,hK,N,hN⟩
    exact ⟨K,hK,N,fun X hx t J V P j s hb => hN X hx t J V P j s hb.narrow⟩
  rintro ⟨K,hK,N,hN⟩
  obtain ⟨M,hM⟩ := narrow_alternative hψ hm hd
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left _ _),max N M,?_⟩
  intro X hx t J V P j s hb
  rcases hM X (by omega) t J V P j s hb with h|h
  · apply h.trans
    have hh : (X:ℝ) ≤ max 1 K * (4*(X:ℝ)) := by
      refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (le_max_left 1 K))
      linarith [Nat.cast_nonneg (α := ℝ) X]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  · apply (hN X (by omega) t J V P j s h).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 K)
      (by positivity)) (by positivity)

end Goldbach19.Boxes
