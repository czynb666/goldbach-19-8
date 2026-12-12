import Goldbach19.SampleRat
import Goldbach19.SampleTagKernel

/-! # Second moment of cell counts with the prime tag fixed -/

namespace Goldbach19.Sample

open AddCircle ArcChoice Collision Finset

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {S Y X L K : ℕ} {J : Finset ℕ} {I : Finset (ℕ × ℕ)} {B : ℝ}

/-- At each positive frequency `d*p`, specifying the prime fixes the gap.
Six different primes from the band would already have product at least `S^6`. -/
theorem band_gap_sum (hY : Y < S^6) (hcut : ∀ d ∈ range L, ∀ p ∈ band S, d*p < Y)
    (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    (∑ p ∈ band S, ∑ d ∈ (range L).erase 0, f (d*p)) ≤ 5 * ∑ d ∈ range Y, f d := by
  let E := band S ×ˢ (range L).erase 0
  let q (z : ℕ × ℕ) := z.2 * z.1
  have hq (z : ℕ × ℕ) (hz : z ∈ E) : q z ∈ (range Y).erase 0 := by
    obtain ⟨hp,hd⟩ := mem_product.mp hz
    obtain ⟨hne,hd'⟩ := mem_erase.mp hd
    exact mem_erase.mpr ⟨mul_ne_zero hne (mem_filter.mp hp).2.ne_zero,
      mem_range.mpr (hcut _ hd' _ hp)⟩
  have hm (n : ℕ) (hn : n ∈ (range Y).erase 0) :
      ((E.filter fun z => q z = n).card:ℝ) ≤ 5 := by
    obtain ⟨hne,hn'⟩ := mem_erase.mp hn
    have hc : (E.filter fun z => q z = n).card ≤ ((band S).filter fun p => p ∣ n).card := by
      apply card_le_card_of_injOn Prod.fst
      · intro z hz
        obtain ⟨hz',he⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨(mem_product.mp hz').1, he ▸ dvd_mul_left z.1 z.2⟩
      · intro a ha b hb he
        have hp := (mem_filter.mp (mem_product.mp (mem_filter.mp ha).1).1).2
        have heq : a.2 * a.1 = b.2 * b.1 :=
          (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
        rw [← he] at heq
        exact Prod.ext he (mul_right_cancel₀ hp.ne_zero heq)
    exact_mod_cast hc.trans (rat_band_dvd_card (k := 5) (Nat.pos_of_ne_zero hne)
      ((mem_range.mp hn').trans hY))
  rw [← sum_product']
  apply (sum_repeated f hq hm (fun d _ => hf d)).trans
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun d _ _ => hf d)) (by norm_num)

theorem tagKernel_band (J : Finset ℕ) (θ : ℕ → AddCircle (1:ℝ))
    (hY : Y < S^6) (hcut : ∀ d ∈ range L, ∀ p ∈ band S, d*p < Y) :
    (∑ p ∈ band S, ∑ i ∈ J, ∑ j ∈ J, tagKernel L (p • θ i - p • θ j)) ≤
      (L:ℝ) * (S * (J.card:ℝ)^2 + 10 * ∑ d ∈ range Y, tagMoment J θ d) := by
  have hm := band_gap_sum hY hcut (tagMoment J θ) (fun _ => sq_nonneg _)
  apply (sum_le_sum (s := band S) fun p _ => tagKernel_upper J θ L p).trans
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_band_le S)) (sq_nonneg _))
    (by linarith only [hm])

private theorem np_le_indices (hI : I ⊆ table J S) (g : ℕ × ℕ → ℕ) (y p : ℕ) :
    np I g y p ≤ ((J.filter fun i => (i,p) ∈ I ∧ g (i,p) = y).card:ℝ) := by
  unfold np
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.fst
  · intro w hw
    obtain ⟨h,hy,hp⟩ := mem_filter.mp hw
    rw [← hp]
    exact mem_filter.mpr ⟨(mem_product.mp (hI h)).1,h,hy⟩
  · intro v hv w hw he
    exact Prod.ext he ((mem_filter.mp hv).2.2.trans (mem_filter.mp hw).2.2.symm)

/-- Charge each retained ordered pair to the cell of its first observation.
All omitted terms of the full kernel sum are nonnegative. -/
theorem tagEnergy_kernel (hI : I ⊆ table J S) (hB : 0 < B) (K : ℕ)
    (θ : ℕ → AddCircle (1:ℝ)) (g : ℕ × ℕ → ℕ)
    (hclose : ∀ p i j, (i,p) ∈ I → (j,p) ∈ I → g (i,p) = g (j,p) →
      ‖p • θ i - p • θ j‖ ≤ 1/B) :
    (⌈B/16⌉₊:ℝ)^2 * tagEnergy I g K S ≤
      4 * ∑ p ∈ band S, ∑ i ∈ J, ∑ j ∈ J, tagKernel ⌈B/16⌉₊ (p • θ i - p • θ j) := by
  let L := ⌈B/16⌉₊
  rw [tagEnergy, sum_comm, mul_sum, mul_sum]
  refine sum_le_sum fun p _ => ?_
  let A (y : ℕ) := J.filter fun i => (i,p) ∈ I ∧ g (i,p) = y
  let F (z : ℕ × ℕ) := tagKernel L (p • θ z.1 - p • θ z.2)
  let b (z : ℕ × ℕ) := g (z.1,p)
  have hf (z : ℕ × ℕ) : 0 ≤ F z := tagKernel_nonneg _ _
  have hcell (y : ℕ) : (L:ℝ)^2 * (np I g y p)^2 ≤
      4 * ∑ z ∈ J ×ˢ J with b z = y, F z := by
    have hs : A y ×ˢ A y ⊆ (J ×ˢ J).filter fun z => b z = y := by
      intro z hz
      obtain ⟨hi,hj⟩ := mem_product.mp hz
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hj).1⟩,
        (mem_filter.mp hi).2.2⟩
    calc
      _ ≤ (L:ℝ)^2 * ((A y).card:ℝ)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (np_le_indices hI g y p) 2) (sq_nonneg _)
      _ = ∑ _z ∈ A y ×ˢ A y, (L:ℝ)^2 := by
        rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, sq ((A y).card:ℝ), mul_comm]
      _ ≤ ∑ z ∈ A y ×ˢ A y, 4 * F z := by
        refine sum_le_sum fun z hz => ?_
        obtain ⟨hi,hj⟩ := mem_product.mp hz
        obtain ⟨hi',hgi⟩ := (mem_filter.mp hi).2
        obtain ⟨hj',hgj⟩ := (mem_filter.mp hj).2
        exact tagKernel_lower hB (hclose p _ _ hi' hj' (hgi.trans hgj.symm))
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
          (fun z _ _ => hf z)) (by norm_num)
  rw [mul_sum]
  apply (sum_le_sum (s := range K) fun y _ => hcell y).trans
  rw [← mul_sum, sum_fiberwise_eq_sum_filter]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z _ _ => hf z)).trans_eq
    (sum_product J J F)

/-- A common scale and the two elementary Fourier bounds suffice; no
separation or injectivity of the retained observations is required. -/
theorem tagEnergy_le_of_close (hI : I ⊆ table J S) (hB : 0 < B) (hBS : B*S = Y)
    (hN : (J.card:ℝ) ≤ B) (hY : Y < S^6) (K : ℕ) (θ : ℕ → AddCircle (1:ℝ))
    (g : ℕ × ℕ → ℕ)
    (hclose : ∀ p i j, (i,p) ∈ I → (j,p) ∈ I → g (i,p) = g (j,p) →
      ‖p • θ i - p • θ j‖ ≤ 1/B)
    (hgrid : (∑ d ∈ range Y, tagMoment J θ d) = (Y:ℝ)*J.card) :
    tagEnergy I g K S ≤ 704 * (S:ℝ) * J.card := by
  let L := ⌈B/16⌉₊
  have hl : B/16 ≤ (L:ℝ) := Nat.le_ceil _
  have hl' : 0 < (L:ℝ) := by linarith
  have hcut (d : ℕ) (hd : d ∈ range L) (p : ℕ) (hp : p ∈ band S) : d*p < Y := by
    have hd' : (d:ℝ) < B/16 := Nat.lt_ceil.mp (mem_range.mp hd)
    have hp' : (p:ℝ) < 2*S := by exact_mod_cast (mem_Ico.mp (mem_filter.mp hp).1).2
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
    have he : (d:ℝ)*p < Y := calc
      _ < B/16 * (2*S) := by gcongr
      _ ≤ (Y:ℝ) := by rw [← hBS]; linarith [mul_nonneg hB.le (Nat.cast_nonneg (α:=ℝ) S)]
    exact_mod_cast he
  have hk := tagKernel_band J θ hY hcut
  rw [hgrid, ← hBS] at hk
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hl')
  apply (tagEnergy_kernel hI hB K θ g hclose).trans
  apply (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 4)).trans
  have hn : (J.card:ℝ)^2 ≤ B * J.card := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg _)
  have hbl : B ≤ 16*(L:ℝ) := by linarith
  calc
    _ ≤ 4 * ((L:ℝ) * (S * (B * J.card) + 10 * (B*S*J.card))) := by gcongr
    _ = 44 * (L:ℝ) * B * S * J.card := by ring
    _ ≤ 44 * (L:ℝ) * (16*L) * S * J.card := by gcongr
    _ = _ := by ring

/-- Cell-tag second moment (16), uniformly over all subtables of the
translated grid and all partitions at least as fine as the sampling scale. -/
theorem tagEnergy_le {t : AddCircle (1:ℝ)} (hI : I ⊆ table J S) (hJ : J ⊆ range (4*X))
    (hN : (J.card:ℝ) ≤ 4*(X:ℝ)/S) (hB : 16 ≤ 4*(X:ℝ)/S)
    (hK : 4*(X:ℝ)/S ≤ K) (hY : 4*X < S^6) :
    tagEnergy I (bin X K t) K S ≤ 1024 * (S:ℝ) * J.card := by
  have hb : 0 < 4*(X:ℝ)/S := by linarith
  have hk : 0 < K := by exact_mod_cast hb.trans_le hK
  have hs : 0 < S := by
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at hY
  have hbs : 4*(X:ℝ)/S*S = ((4*X:ℕ):ℝ) := by
    rw [div_mul_cancel₀ _ (by positivity)]
    push_cast
    rfl
  have hy : 0 < 4*X := by
    have : (0:ℝ) < ((4*X:ℕ):ℝ) := hbs ▸ mul_pos hb (Nat.cast_pos.mpr hs)
    exact_mod_cast this
  refine (tagEnergy_le_of_close hI hb hbs hN hY K (fun i => t + sample X i)
    (bin X K t) ?_ ?_).trans (by gcongr; norm_num)
  · intro p i j _ _ he
    have hh : ‖orbitLabel X t (i,p) - orbitLabel X t (j,p)‖ < 1/(K:ℝ) := cell_close hk he
    exact hh.le.trans (one_div_le_one_div_of_le hb hK)
  · simpa only [sample, Nat.cast_mul, Nat.cast_ofNat] using tagMoment_grid hy hJ t

end Goldbach19.Sample
