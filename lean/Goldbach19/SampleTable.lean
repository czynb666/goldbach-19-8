import Goldbach19.LabelGroup

/-! # Prime observations on a half-open partition of the circle -/

namespace Goldbach19.Sample

open AddCircle Finset Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def band (S : ℕ) : Finset ℕ := (Ico S (2*S)).filter Nat.Prime

def table (J : Finset ℕ) (S : ℕ) : Finset (ℕ × ℕ) := J ×ˢ band S

theorem card_band_le (S : ℕ) : (band S).card ≤ S := by
  apply (card_filter_le _ _).trans
  rw [Nat.card_Ico]
  omega

noncomputable def cell (K : ℕ) (x : AddCircle (1:ℝ)) : ℕ :=
  ⌊(K:ℝ) * (equivIco 1 0 x).val⌋₊

noncomputable def center (K y : ℕ) : AddCircle (1:ℝ) :=
  ((((y:ℝ) + 1/2) / K : ℝ) : AddCircle (1:ℝ))

variable {K : ℕ}

theorem cell_bounds (K : ℕ) (x : AddCircle (1:ℝ)) :
    (cell K x : ℝ) ≤ (K:ℝ) * (equivIco 1 0 x).val ∧
      (K:ℝ) * (equivIco 1 0 x).val < cell K x + (1:ℝ) :=
  ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (equivIco 1 0 x).property.1),
    Nat.lt_floor_add_one _⟩

theorem cell_lt (hK : 0 < K) (x : AddCircle (1:ℝ)) : cell K x < K := by
  have hu : (equivIco 1 0 x).val < 1 := by simpa using (equivIco 1 0 x).property.2
  exact Nat.cast_lt (α:=ℝ) |>.mp ((cell_bounds K x).1.trans_lt
    (mul_lt_of_lt_one_right (by positivity) hu))

private theorem norm_lift_le (z : ℝ) : ‖(z : AddCircle (1:ℝ))‖ ≤ |z| := by
  rcases le_total |z| (|(1:ℝ)|/2) with h | h
  · exact ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr h).le
  · exact (AddCircle.norm_le_half_period 1 one_ne_zero).trans h

theorem cell_close (hK : 0 < K) {x y : AddCircle (1:ℝ)} (h : cell K x = cell K y) :
    ‖x-y‖ < 1/(K:ℝ) := by
  have hx := cell_bounds K x
  rw [h] at hx
  have hy := cell_bounds K y
  have hp : 0 < (K:ℝ) := by positivity
  have hu := norm_lift_le ((equivIco 1 0 x).val - (equivIco 1 0 y).val)
  rw [AddCircle.coe_sub, AddCircle.coe_equivIco, AddCircle.coe_equivIco] at hu
  apply hu.trans_lt
  rw [lt_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, abs_lt]
  constructor <;> linarith

theorem center_close (hK : 0 < K) (x : AddCircle (1:ℝ)) :
    ‖x - center K (cell K x)‖ ≤ 1/(2*(K:ℝ)) := by
  have hx := cell_bounds K x
  have hp : 0 < (K:ℝ) := by positivity
  have hu := norm_lift_le ((equivIco 1 0 x).val - ((cell K x:ℝ) + 1/2)/K)
  rw [AddCircle.coe_sub, AddCircle.coe_equivIco] at hu
  apply hu.trans
  rw [abs_le]
  constructor <;> field_simp <;> linarith

noncomputable def bin (X K : ℕ) (t : AddCircle (1:ℝ)) (w : ℕ × ℕ) : ℕ :=
  cell K (orbitLabel X t w)

noncomputable def n (I : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) (y : ℕ) : ℝ :=
  ((I.filter fun w => g w = y).card:ℝ)

noncomputable def np (I : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) (y p : ℕ) : ℝ :=
  ((I.filter fun w => g w = y ∧ w.2 = p).card:ℝ)

noncomputable def energy (I : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) (K : ℕ) : ℝ :=
  ∑ y ∈ range K, (n I g y)^2

noncomputable def tagEnergy (I : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) (K S : ℕ) : ℝ :=
  ∑ y ∈ range K, ∑ p ∈ band S, (np I g y p)^2

end Goldbach19.Sample
