import Goldbach19.FlatLength

/-! # Reduction to products with at least three zeta or log factors -/

namespace Goldbach19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Filter

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X Y j : ℕ} {δ V P : ℝ} {t : AddCircle (1:ℝ)}
  {J : Finset ℕ} {s : Shape (4*X) j}

theorem length_of_widths {A B : ℝ} (s : Shape Y j) (hj : 1 ≤ j)
    (ha : ∀ i : Fin j, (width s (.inl i):ℝ) ≤ A)
    (hb : ∀ i : FlatIndex j, (width s (.inr i):ℝ) ≤ B) :
    (length s:ℝ) ≤ (A*B)^j := by
  have hb' : Fintype.card (FlatIndex j) = j := by
    simp only [FlatIndex,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
    omega
  have ht (ι : Type) [Fintype ι] (e : ι → Part j) (a : ℝ)
      (h : ∀ i, (width s (e i):ℝ) ≤ a) :
      (∏ i, (width s (e i):ℝ)) ≤ a^Fintype.card ι := by
    rw [← card_univ,← prod_const]
    exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => h i)
  have h₁ := ht _ .inl A ha
  have h₂ := ht _ .inr B hb
  rw [Fintype.card_fin] at h₁
  rw [hb'] at h₂
  change ((∏ i, width s i : ℕ):ℝ) ≤ _
  rw [Nat.cast_prod,Fintype.prod_sum_type,mul_pow]
  exact mul_le_mul h₁ h₂ (by positivity) ((by positivity : 0 ≤ ∏ i : Fin j,
    (width s (.inl i):ℝ)).trans h₁)

theorem flat_width (hx : 1 ≤ (X:ℝ)) (hx' : 8 ≤ (X:ℝ)^(3*δ/16))
    (hb : ProductBlock ψ X δ t J V P j s)
    (i : FlatIndex j)
    (hw : (width s (.inr i):ℝ)*V ≤ (length s:ℝ) * (X:ℝ)^(δ/16)) :
    (width s (.inr i):ℝ) ≤ (X:ℝ)^(5/16-δ/4) := by
  have hp := zero_lt_one.trans_le hx
  have hJ : J.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_trans (by positivity) hb.critical.2.1))
  obtain ⟨k,hk⟩ := hJ
  have hh := hb.block.2.2.2 k hk
  have hu : (length s:ℝ) ≤ 4*X := by exact_mod_cast hb.upper.le
  apply le_of_mul_le_mul_right _ (show 0 < (X:ℝ)^(11/16+δ/2) by positivity)
  calc
    _ ≤ (width s (.inr i):ℝ) * (2*V) :=
      mul_le_mul_of_nonneg_left (hh.1.trans hh.2.2.1.2).le (Nat.cast_nonneg _)
    _ ≤ 8 * X * (X:ℝ)^(δ/16) := by
      linarith only [hw, mul_le_mul_of_nonneg_right hu (show 0 ≤ (X:ℝ)^(δ/16) by positivity)]
    _ ≤ (X:ℝ)^(3*δ/16) * X * (X:ℝ)^(δ/16) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx' hp.le) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hp, ← Real.rpow_add_one hp.ne', ← Real.rpow_add hp]
      congr 1
      ring

theorem three_factors (hδ : 0 < δ) (hx : 4 ≤ X)
    (hb : ProductBlock ψ X δ t J V P j s)
    (hf : ∀ i : FlatIndex j, (width s (.inr i):ℝ) ≤ (X:ℝ)^(5/16-δ/4)) :
    3 ≤ j := by
  have h : (4:ℝ) ≤ X := by exact_mod_cast hx
  have hx' : 1 ≤ (X:ℝ) := by linarith
  have hp := zero_lt_one.trans_le hx'
  have hs : (⌊Real.sqrt (4*X:ℕ)⌋₊:ℝ) ≤ X := by
    apply (Nat.floor_le (Real.sqrt_nonneg _)).trans
    apply Real.sqrt_le_iff.mpr
    push_cast
    exact ⟨hp.le, by nlinarith⟩
  have ha (i : Fin j) : (width s (.inl i):ℝ) ≤ (X:ℝ)^(1/16:ℝ) :=
    (hb.restricted i).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hs (by norm_num))
  have hb' (i : FlatIndex j) : (width s (.inr i):ℝ) ≤ (X:ℝ)^(5/16:ℝ) :=
    (hf i).trans (Real.rpow_le_rpow_of_exponent_le hx' (by linarith))
  have hl := length_of_widths s (mem_Icc.mp hb.order).1 ha hb'
  rw [← Real.rpow_add hp, ← Real.rpow_mul_natCast hp.le] at hl
  by_contra! hj
  have hj' : (j:ℝ) ≤ 2 := by exact_mod_cast (show j ≤ 2 by omega)
  exact (not_le_of_gt hb.long) (hl.trans
    (Real.rpow_le_rpow_of_exponent_le hx' (by linarith only [hj',hδ])))

/-- The old product conditions with the same direction and height, together
with necessary restrictions on every zeta and log interval. -/
structure FlatBlock (ψ : ℝ → ℝ) (X : ℕ) (δ : ℝ) (t : AddCircle (1:ℝ))
    (J : Finset ℕ) (V P : ℝ) (j : ℕ) (s : Shape (4*X) j) : Prop where
  product : ProductBlock ψ X δ t J V P j s
  order : 3 ≤ j
  localLength : ∀ i : FlatIndex j,
    (width s (.inr i):ℝ) * V ≤ (length s:ℝ) * (X:ℝ)^(δ/16)
  upper : ∀ i : FlatIndex j, (width s (.inr i):ℝ) ≤ (X:ℝ)^(5/16-δ/4)

/-- The count still required on products surviving the flat-variable test. -/
def FlatCount (ψ : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ t J V P j (s : Shape (4*X) j), FlatBlock ψ X δ t J V P j s →
      (J.card:ℝ) * V^4 ≤ K * (4*(X:ℝ)) * (X:ℝ)^(19/8 + δ)

theorem flat_of_products (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ t J V P j (s : Shape (4*X) j),
      ProductBlock ψ X δ t J V P j s → FlatBlock ψ X δ t J V P j s := by
  obtain ⟨N,hN⟩ := flat_eventually hψ hm (show 0 < δ/16 by positivity) hδ
  have ht := (tendsto_rpow_atTop (show 0 < 3*δ/16 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop 8))
  refine ⟨max 4 (max N M),?_⟩
  intro X hX t J V P j s hb
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hs := hN X (by omega) t J V P j s hb
  have hf := fun i => flat_width hx (hM X (by omega)) hb i (hs i)
  exact ⟨hb,three_factors hδ (by omega) hb hf,hs,hf⟩

theorem products_iff_flat (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hδ : 0 < δ) :
    ProductCount ψ δ ↔ FlatCount ψ δ := by
  constructor
  · rintro ⟨K,hK,N,hN⟩
    exact ⟨K,hK,N,fun X hx t J V P j s hb => hN X hx t J V P j s hb.product⟩
  rintro ⟨K,hK,N,hN⟩
  obtain ⟨M,hM⟩ := flat_of_products hψ hm hδ
  exact ⟨K,hK,max N M,fun X hx t J V P j s hb =>
    hN X (by omega) t J V P j s (hM X (by omega) t J V P j s hb)⟩

end Goldbach19.Boxes
