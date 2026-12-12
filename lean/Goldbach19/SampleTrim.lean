import Goldbach19.SampleTable

/-! # Pruning by cell and then by prime within each surviving cell -/

namespace Goldbach19.Sample

open Finset

variable {I A : Finset (ℕ × ℕ)} {J : Finset ℕ} {g : ℕ × ℕ → ℕ} {K S : ℕ}
  {T U R W L μ : ℝ}

private theorem count_on_fiber {P Q : ℕ × ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    {b : Prop} [Decidable b] (h : ∀ w, Q w → (P w ↔ b)) :
    (((I.filter P).filter Q).card : ℝ) = if b then ((I.filter Q).card : ℝ) else 0 := by
  rw [filter_comm, filter_congr (p := P) (q := fun _ => b)
    (fun w hw => h w (mem_filter.mp hw).2), filter_const]
  split <;> simp

private theorem n_subtable (h : A ⊆ I) (g : ℕ × ℕ → ℕ) (y : ℕ) :
    n A g y ≤ n I g y :=
  Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))

private theorem tagEnergy_subtable (h : A ⊆ I) (g : ℕ × ℕ → ℕ) (K S : ℕ) :
    tagEnergy A g K S ≤ tagEnergy I g K S := by
  refine sum_le_sum fun y _ => sum_le_sum fun p _ => ?_
  unfold np
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr
    (card_le_card (filter_subset_filter _ h))) 2

private theorem n_eq_sum_tags (hI : I ⊆ table J S) (g : ℕ × ℕ → ℕ) (y : ℕ) :
    n I g y = ∑ p ∈ band S, np I g y p := by
  have hm : ∀ w ∈ I.filter (fun w => g w = y), w.2 ∈ band S :=
    fun _ hw => (mem_product.mp (hI (mem_filter.mp hw).1)).2
  unfold n np
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := band S) hm, Nat.cast_sum]
  simp only [filter_filter]

/-- Whole cells have no cross terms between the kept and discarded tables.
Apply the subtable bound just to the discarded part. -/
theorem trim_cells (hg : ∀ w ∈ I, g w < K) (hT : 0 ≤ T)
    (h15 : ∀ D ⊆ I, energy D g K ≤ 42*T*D.card + 46*U) :
    ∃ A ⊆ I, (∀ y, n A g y ≤ 128*T) ∧ energy I g K ≤ energy A g K + 69*U := by
  let A := I.filter fun w => n I g (g w) ≤ 128*T
  let D := I.filter fun w => ¬ n I g (g w) ≤ 128*T
  have hD : D ⊆ I := filter_subset _ _
  have ha (y : ℕ) : n A g y = if n I g y ≤ 128*T then n I g y else 0 := by
    apply count_on_fiber
    intro w hw
    rw [hw]
  have hd (y : ℕ) : n D g y = if ¬ n I g y ≤ 128*T then n I g y else 0 := by
    apply count_on_fiber
    intro w hw
    rw [hw]
  refine ⟨A, filter_subset _ _, fun y => ?_, ?_⟩
  · rw [ha]
    split
    · assumption
    · positivity
  have hsplit : energy I g K = energy A g K + energy D g K := by
    unfold energy
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : n I g y ≤ 128*T <;> simp [ha, hd, h]
  have hcount : (D.card : ℝ) = ∑ y ∈ range K, n D g y := by
    have hm : ∀ w ∈ D, g w ∈ range K := fun w hw => mem_range.mpr (hg w (hD hw))
    rw [card_eq_sum_card_fiberwise (f := g) (t := range K) hm, Nat.cast_sum]
    rfl
  have hmass : 128*T*D.card ≤ energy D g K := by
    rw [hcount, mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [hd]
    split
    · next h =>
        rw [sq]
        exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (Nat.cast_nonneg _)
    · simp
  rw [hsplit]
  linarith only [hmass, h15 D hD, mul_nonneg hT (Nat.cast_nonneg D.card)]

/-- Within a light cell, each deleted record costs at most twice the cap.
Charge its threshold to the square of the multiplicity of its prime. -/
theorem trim_tags (hI : I ⊆ table J S) (hμ : 0 ≤ μ) (hR : ∀ y, n I g y ≤ R) (K : ℕ) :
    ∃ A ⊆ I, (∀ y p, np A g y p ≤ μ) ∧
      μ * (energy I g K - energy A g K) ≤ 2*R * tagEnergy I g K S := by
  let A := I.filter fun w => np I g (g w) w.2 ≤ μ
  have hA : A ⊆ I := filter_subset _ _
  have ha (y p : ℕ) : np A g y p = if np I g y p ≤ μ then np I g y p else 0 := by
    apply count_on_fiber
    intro w hw
    rw [hw.1, hw.2]
  refine ⟨A, hA, fun y p => ?_, ?_⟩
  · rw [ha]
    split <;> assumption
  unfold energy tagEnergy
  rw [← sum_sub_distrib, mul_sum, mul_sum]
  refine sum_le_sum fun y _ => ?_
  have hcost : μ * (n I g y - n A g y) ≤ ∑ p ∈ band S, (np I g y p)^2 := by
    rw [n_eq_sum_tags hI, n_eq_sum_tags (hA.trans hI), ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [ha]
    split
    · rw [sub_self, mul_zero]
      exact sq_nonneg _
    · next h =>
        rw [sub_zero, sq]
        exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (Nat.cast_nonneg _)
  have hn := n_subtable hA g y
  have hr : 0 ≤ R := (show 0 ≤ n I g y from Nat.cast_nonneg _).trans (hR y)
  calc
    _ = (n I g y + n A g y) * (μ * (n I g y - n A g y)) := by ring
    _ ≤ _ := mul_le_mul (by linarith only [hn, hR y]) hcost
      (mul_nonneg hμ (sub_nonneg.mpr hn)) (by positivity)

/-- Two deletions with the constants of (11), (15), (16). The tagged bound
is needed only on the initial table, not uniformly on all subtables. -/
theorem trim (hI : I ⊆ table J S) (hg : ∀ w ∈ I, g w < K)
    (hW : 0 < W) (h11 : W ≤ energy I g K) (hT : 0 ≤ T) (hTS : T ≤ S)
    (h15 : ∀ D ⊆ I, energy D g K ≤ 42*T*D.card + 46*(S:ℝ)*J.card*L)
    (h16 : tagEnergy I g K S ≤ 1024*(S:ℝ)*J.card)
    (hbudget : 69*(S:ℝ)*J.card*L ≤ W/4) (hμ : μ = 2^20*(S:ℝ)^2*J.card/W) :
    ∃ A ⊆ I, (∀ y, n A g y ≤ 128*T) ∧ (∀ y p, np A g y p ≤ μ) ∧
      W/2 ≤ energy A g K := by
  have hpos : 0 < μ := by
    obtain ⟨w, hw⟩ : I.Nonempty := by
      by_contra he
      have : W ≤ 0 := by simpa [not_nonempty_iff_eq_empty.mp he, energy, n] using h11
      exact hW.not_ge this
    obtain ⟨hj, hp⟩ := mem_product.mp (hI hw)
    have hN : 0 < J.card := card_pos.mpr ⟨_, hj⟩
    have hS : 0 < S := (card_pos.mpr ⟨_, hp⟩).trans_le (card_band_le S)
    rw [hμ]
    positivity
  obtain ⟨B, hB, hcap, hfirst⟩ := trim_cells (U := (S:ℝ)*J.card*L) hg hT
    (fun D hD => by simpa only [mul_assoc] using h15 D hD)
  obtain ⟨A, hA, htag, hsecond⟩ := trim_tags (hB.trans hI) hpos.le hcap K
  refine ⟨A, hA.trans hB, fun y => (n_subtable hA g y).trans (hcap y), htag, ?_⟩
  have hloss : energy B g K - energy A g K ≤ W/4 := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    calc
      _ ≤ 2*(128*T) * tagEnergy B g K S := hsecond
      _ ≤ 2*(128*T) * (1024*(S:ℝ)*J.card) := mul_le_mul_of_nonneg_left
        ((tagEnergy_subtable hB g K S).trans h16) (by positivity)
      _ ≤ 2*(128*(S:ℝ)) * (1024*(S:ℝ)*J.card) :=
        mul_le_mul_of_nonneg_right (by linarith only [hTS]) (by positivity)
      _ = μ * (W/4) := by rw [hμ]; field_simp; ring
  linarith only [h11, hfirst, hbudget, hloss]

/-- Specialization to all observation-prime pairs in the circle partition. -/
theorem trim_table {X : ℕ} {t : AddCircle (1:ℝ)} (hK : 0 < K)
    (hW : 0 < W) (h11 : W ≤ energy (table J S) (bin X K t) K)
    (hT : 0 ≤ T) (hTS : T ≤ S)
    (h15 : ∀ D ⊆ table J S, energy D (bin X K t) K ≤ 42*T*D.card + 46*(S:ℝ)*J.card*L)
    (h16 : tagEnergy (table J S) (bin X K t) K S ≤ 1024*(S:ℝ)*J.card)
    (hbudget : 69*(S:ℝ)*J.card*L ≤ W/4) :
    ∃ A ⊆ table J S, (∀ y, n A (bin X K t) y ≤ 128*T) ∧
      (∀ y p, np A (bin X K t) y p ≤ 2^20*(S:ℝ)^2*J.card/W) ∧
      W/2 ≤ energy A (bin X K t) K :=
  trim (Subset.refl _) (fun w _ => cell_lt hK (Collision.orbitLabel X t w))
    hW h11 hT hTS h15 h16 hbudget rfl

end Goldbach19.Sample
