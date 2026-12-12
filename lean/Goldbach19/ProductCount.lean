import Goldbach19.ProductLength
import Goldbach19.CriticalCount

/-! # Reduction to long Heath-Brown products selected on the same critical block -/

namespace Goldbach19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- A witness uses the original translate, observations, phases and height.
The length is the product of the left endpoints of the dyadic intervals. -/
structure ProductBlock (ψ : ℝ → ℝ) (X : ℕ) (δ : ℝ) (t : AddCircle (1:ℝ))
    (J : Finset ℕ) (V P : ℝ) (j : ℕ) (s : Shape (4*X) j) : Prop where
  block : Block ψ X δ t J V P
  critical : Critical X δ t J V P
  energy : (J.card:ℝ) * V^2 ≤ (4*(X:ℝ))^2 * Real.log (4*(X:ℝ))^2
  order : j ∈ Icc 1 40
  large : Large ψ X t J V j s
  upper : length s < 4*X
  restricted : ∀ i : Fin j, ((2^(s.1 i).val : ℕ) : ℝ) ≤ (⌊Real.sqrt (4*X:ℕ)⌋₊:ℝ)^(1/16:ℝ)
  mass : (J.card:ℝ) * V^2 ≤ (X:ℝ) * (length s:ℝ) * (X:ℝ)^(δ/2)
  coupled : (X:ℝ)^(19/8+δ/2) < (length s:ℝ) * V^2
  long : (X:ℝ)^(7/8+δ/4) < (length s:ℝ)

/-- Remaining uniform estimate. No assertion of this proposition is made here. -/
def ProductCount (ψ : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ t J V P j (s : Shape (4*X) j), ProductBlock ψ X δ t J V P j s →
      (J.card:ℝ) * V^4 ≤ K * (4*(X:ℝ)) * (X:ℝ)^(19/8 + δ)

variable {ψ : ℝ → ℝ} {δ : ℝ}

theorem forced_length {x V M L : ℝ} (hx : 0 < x)
    (hv : V^2 ≤ x^(3/2+δ/4)) (hl : 0 ≤ L)
    (h : x * x^(19/8+δ) < M * V^4) (he : M * V^2 ≤ x * L * x^(δ/2)) :
    x^(19/8+δ/2) < L * V^2 ∧ x^(7/8+δ/4) < L := by
  have hc : x^(19/8+δ/2) < L * V^2 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ x * x^(δ/2) by positivity)
    rw [mul_assoc x,← Real.rpow_add hx,show δ/2+(19/8+δ/2) = 19/8+δ by ring]
    apply h.trans_le
    rw [show M * V^4 = M * V^2 * V^2 by ring]
    exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq (by ring)
  refine ⟨hc,?_⟩
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ x^(3/2+δ/4) by positivity)
  rw [← Real.rpow_add hx,show 7/8+δ/4+(3/2+δ/4) = 19/8+δ/2 by ring]
  exact hc.trans_le (mul_le_mul_of_nonneg_left hv hl)

theorem products_of_excess (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ t J V P, Block ψ X δ t J V P →
      Critical X δ t J V P → (X:ℝ)*(X:ℝ)^(19/8+δ) < (J.card:ℝ)*V^4 →
      ∃ j, ∃ s : Shape (4*X) j, ProductBlock ψ X δ t J V P j s := by
  obtain ⟨N,hN⟩ := energy_eventually hψ hm hδ
  refine ⟨max 4 N,?_⟩
  intro X hx t J V P hb hc he
  have hX : 0 < X := by omega
  have hn : J.Nonempty := card_pos.mp (Nat.cast_pos.mp
    (lt_trans (by positivity) hc.2.1))
  obtain ⟨j,hj,s,hs,hu,hr⟩ := selected hψ (by omega) hb hn
  have h := hN X (by omega) δ t J V P hb hn j hj s hs
  obtain ⟨h1,h2⟩ := forced_length (by positivity) hc.2.2.2.1 (Nat.cast_nonneg _) he h
  exact ⟨j,s,hb,hc,block_energy hψ hm hX hb,hj,hs,hu,hr,h,h1,h2⟩

theorem critical_of_products (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hδ : 0 < δ) (hpr : ProductCount ψ δ) : CriticalCount ψ δ := by
  obtain ⟨N,hN⟩ := products_of_excess hψ hm hδ
  obtain ⟨K,hK,M,hM⟩ := hpr
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left _ _),max N M,?_⟩
  intro X hx t J V P hb hc
  rcases le_or_gt ((J.card:ℝ) * V^4) ((X:ℝ) * (X:ℝ)^(19/8+δ)) with hle|he
  · apply hle.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (show (X:ℝ) ≤ 4*X by linarith [Nat.cast_nonneg (α := ℝ) X]).trans
      (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  obtain ⟨j,s,h⟩ := hN X (by omega) t J V P hb hc he
  apply (hM X (by omega) t J V P j s h).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (by positivity)) (by positivity)

theorem critical_iff_products (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hδ : 0 < δ) : CriticalCount ψ δ ↔ ProductCount ψ δ := by
  refine ⟨?_,critical_of_products hψ hm hδ⟩
  rintro ⟨K,hK,N,hN⟩
  exact ⟨K,hK,N,fun X hx t J V P _ _ h => hN X hx t J V P h.block h.critical⟩

end Goldbach19.Boxes
