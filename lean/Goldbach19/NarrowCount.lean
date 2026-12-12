import Goldbach19.QuarterAtom

/-! # The count on products with all widths strictly below X^(1/4) -/

namespace Goldbach19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Filter

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P : ℝ} {J : Finset ℕ}
  {t : AddCircle (1:ℝ)} {s : Shape (4*X) j}

theorem restricted_twentyfourth (hx : 1 ≤ (X:ℝ)) (hu : 4 ≤ (X:ℝ)^(1/3:ℝ))
    (hb : ProductBlock ψ X δ t J V P j s) (i : Fin j) :
    (width s (.inl i):ℝ) ≤ (X:ℝ)^(1/24:ℝ) := by
  have hp := zero_lt_one.trans_le hx
  have hs : (⌊Real.sqrt (4*X:ℕ)⌋₊:ℝ) ≤ (X:ℝ)^(2/3:ℝ) := by
    apply (Nat.floor_le (Real.sqrt_nonneg _)).trans
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    push_cast
    apply (mul_le_mul_of_nonneg_right hu hp.le).trans_eq
    rw [← Real.rpow_add_one hp.ne',← Real.rpow_mul_natCast hp.le]
    congr 1
    push_cast
    ring
  apply (hb.restricted i).trans
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hs (by norm_num : (0:ℝ) ≤ 1/16)).trans_eq ?_
  rw [← Real.rpow_mul hp.le]
  congr 1
  ring

theorem four_factors (hd : 0 < δ) (hx : 1 ≤ (X:ℝ))
    (hb : ProductBlock ψ X δ t J V P j s)
    (ha : ∀ i : Fin j, (width s (.inl i):ℝ) ≤ (X:ℝ)^(1/24:ℝ))
    (hf : ∀ i : FlatIndex j, (width s (.inr i):ℝ) < (X:ℝ)^(1/4:ℝ)) :
    4 ≤ j := by
  have hp := zero_lt_one.trans_le hx
  have h := length_of_widths s (mem_Icc.mp hb.order).1 ha (fun i => (hf i).le)
  rw [← Real.rpow_add hp, ← Real.rpow_mul_natCast hp.le] at h
  by_contra! hj
  have hj' : (j:ℝ) ≤ 3 := by exact_mod_cast (show j ≤ 3 by omega)
  exact hb.long.not_ge (h.trans
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hj',hd])))

/-- The count still required. The original set, translated samples, signed
pairing, cutoff, denominator and height are unchanged. -/
structure NarrowBlock (ψ : ℝ → ℝ) (X : ℕ) (δ : ℝ) (t : AddCircle (1:ℝ))
    (J : Finset ℕ) (V P : ℝ) (j : ℕ) (s : Shape (4*X) j) : Prop where
  flat : FlatBlock ψ X δ t J V P j s
  order : 4 ≤ j
  short : ∀ i : Fin j, (width s (.inl i):ℝ) ≤ (X:ℝ)^(1/24:ℝ)
  narrow : ∀ i : FlatIndex j, (width s (.inr i):ℝ) < (X:ℝ)^(1/4:ℝ)

/-- Arithmetic estimate for the remaining narrow products. -/
def NarrowCount (ψ : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ t J V P j (s : Shape (4*X) j), NarrowBlock ψ X δ t J V P j s →
      (J.card:ℝ) * V^4 ≤ K * (4*(X:ℝ)) * (X:ℝ)^(19/8 + δ)

/-- A large single factor pays the target on the full observation set.
Otherwise at least four zeta/log factors survive. -/
theorem flat_alternative (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ t J V P j (s : Shape (4*X) j),
      FlatBlock ψ X δ t J V P j s →
      (J.card:ℝ)*V^4 ≤ (X:ℝ)*(X:ℝ)^(19/8+δ) ∨ NarrowBlock ψ X δ t J V P j s := by
  obtain ⟨N,hN⟩ := quarter_eventually hψ hm hd
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop 4))
  refine ⟨max 1 (max N M),?_⟩
  intro X hX t J V P j s hb
  by_cases hf : ∀ i : FlatIndex j, (width s (.inr i):ℝ) < (X:ℝ)^(1/4:ℝ)
  · have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have ha := restricted_twentyfourth hx (hM X (by omega)) hb.product
    exact .inr ⟨hb,four_factors hd hx hb.product ha hf,ha,hf⟩
  push Not at hf
  obtain ⟨i,hi⟩ := hf
  exact .inl (hN X (by omega) t J V P j s hb i hi)

theorem flat_iff_narrow (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hd : 0 < δ) :
    FlatCount ψ δ ↔ NarrowCount ψ δ := by
  constructor
  · rintro ⟨K,hK,N,hN⟩
    exact ⟨K,hK,N,fun X hx t J V P j s hb => hN X hx t J V P j s hb.flat⟩
  rintro ⟨K,hK,N,hN⟩
  obtain ⟨M,hM⟩ := flat_alternative hψ hm hd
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
