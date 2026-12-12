import Goldbach19.LiftGraphKernel
import Goldbach19.SampleTag

/-! # Spectral cost over the prime band on the fine grid -/

namespace Goldbach19.LiftGraph

open AddCircle Finset Sample

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private noncomputable def centerMass (K : ℕ) (w : ℕ → ℝ) (d : ℕ) : ℝ :=
  ‖∑ i ∈ range K, (w i : ℂ) * fourier (d:ℤ) (center K i)‖ ^ 2

/-- The half-cell offset is a common unit factor at each frequency. -/
private theorem centerMass_parseval {K : ℕ} (hK : 0 < K) (w : ℕ → ℝ) :
    (∑ d ∈ range K, centerMass K w d) = (K:ℝ) * ∑ i ∈ range K, (w i)^2 := by
  have hv := Boxes.parseval hK (fun i => (w i : ℂ)) 0
  simp only [zero_add, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hv
  rw [← hv]
  refine sum_congr rfl fun d _ => ?_
  let z : AddCircle (1:ℝ) := (((d:ℝ) / K : ℝ) : AddCircle (1:ℝ))
  have hc (i : ℕ) : d • center K i = d • center K 0 + i • z := by
    unfold center z
    rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul,
      ← AddCircle.coe_add, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_zero]
    apply congrArg (fun x : ℝ => (x : AddCircle (1:ℝ)))
    ring
  have he (i : ℕ) : (w i : ℂ) * fourier (d:ℤ) (center K i) =
      fourier (d:ℤ) (center K 0) * ((w i : ℂ) * fourier (i:ℤ) z) := by
    simp only [fourier_apply, natCast_zsmul, hc i, toCircle_add, Circle.coe_mul]
    exact mul_left_comm _ _ _
  simp only [centerMass, he, ← mul_sum, norm_mul,
    show ‖fourier (d:ℤ) (center K 0)‖ = 1 from Circle.norm_coe _, one_mul, z]

/-- Real weights give the same mass for both signs of a gap. -/
private theorem wave_gap (K : ℕ) (w : ℕ → ℝ) (s h k : ℕ) :
    ‖wave K w s (h,k)‖^2 = centerMass K w (Nat.dist h k * s) := by
  have he (d i : ℕ) : fourier (d:ℤ) (s • center K i) =
      fourier ((d*s:ℕ):ℤ) (center K i) := by
    rw [fourier_apply, fourier_apply, natCast_zsmul, natCast_zsmul, mul_smul]
  simp only [wave, centerMass]
  rcases le_total k h with hh | hh
  · rw [Nat.dist_eq_sub_of_le_right hh, ← Nat.cast_sub hh]
    simp_rw [he]
  · rw [Nat.dist_eq_sub_of_le hh, show (h:ℤ)-k = -((k-h:ℕ):ℤ) by omega]
    conv_rhs => rw [← Complex.norm_conj]
    simp only [fourier_neg, he, map_sum, map_mul, Complex.conj_ofReal]

private theorem wave_sum_le (K L : ℕ) (w : ℕ → ℝ) (s : ℕ) :
    (∑ a ∈ range L ×ˢ range L, ‖wave K w s a‖^2) ≤
      (L:ℝ) * ((∑ i ∈ range K, w i)^2 + 2 * ∑ d ∈ (range L).erase 0, centerMass K w (d*s)) := by
  rw [sum_product]
  simp_rw [wave_gap]
  let f (d : ℕ) := centerMass K w (d*s)
  have hzero : f 0 = (∑ i ∈ range K, w i)^2 := by
    simp only [f, centerMass, zero_mul, Nat.cast_zero, fourier_zero, mul_one,
      ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hrow (h : ℕ) (hh : h ∈ range L) :
      (∑ k ∈ range L, f (Nat.dist h k)) ≤ f 0 + 2 * ∑ d ∈ (range L).erase 0, f d := by
    rw [← add_sum_erase _ _ hh, Nat.dist_eq_zero rfl]
    apply add_le_add le_rfl
    apply Collision.sum_repeated f _ _ (fun _ _ => sq_nonneg _)
    · intro k hk
      obtain ⟨hne,hk'⟩ := mem_erase.mp hk
      have h₁ := mem_range.mp hh
      have h₂ := mem_range.mp hk'
      rw [mem_erase, mem_range, Nat.dist]
      omega
    · intro d _
      have hs : (((range L).erase h).filter fun k => Nat.dist h k = d) ⊆ {h-d,h+d} := by
        intro k hk
        have hk' := (mem_filter.mp hk).2
        rw [Nat.dist] at hk'
        rw [mem_insert, mem_singleton]
        omega
      exact_mod_cast (card_le_card hs).trans card_le_two
  simpa only [hzero, sum_const, card_range, nsmul_eq_mul] using sum_le_sum hrow

private theorem wave_sum_band {K S L : ℕ} (hK : 0 < K) (hKS : K < S^6)
    (hcut : ∀ d ∈ range L, ∀ s ∈ band S, d*s < K) (w : ℕ → ℝ) :
    (∑ s ∈ band S, ∑ a ∈ range L ×ˢ range L, ‖wave K w s a‖^2) ≤
      (L:ℝ) * (S * (∑ i ∈ range K, w i)^2 + 10 * (K:ℝ) * ∑ i ∈ range K, (w i)^2) := by
  have hm := band_gap_sum hKS hcut (centerMass K w) (fun _ => sq_nonneg _)
  rw [centerMass_parseval hK w] at hm
  apply (sum_le_sum (s := band S) fun s _ => wave_sum_le K L w s).trans
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_band_le S)) (sq_nonneg _))
    (by linarith only [hm])

/-- The zero gap costs the square of the total weight. Each positive frequency
below `K` occurs for at most five primes, with two possible gap signs. -/
theorem specCost_band {K S : ℕ} (hK : 0 < K) (hS : 0 < S) (hKS : K < S^6) (w : ℕ → ℝ) :
    (∑ s ∈ band S, specCost K (spanLen K S) w s) ≤ 256 * (S:ℝ) / K *
      (S * (∑ i ∈ range K, w i)^2 + 10 * (K:ℝ) * ∑ i ∈ range K, (w i)^2) := by
  let L := spanLen K S
  have hl : (K:ℝ) / (4*S) / 16 ≤ (L:ℝ) := Nat.le_ceil _
  have hlp : 0 < (L:ℝ) := lt_of_lt_of_le (by positivity) hl
  have hscale : 4 / (L:ℝ)^2 * L ≤ 256 * (S:ℝ) / K := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ (by norm_num), div_le_iff₀ (by positivity)] at hl
    linarith only [mul_le_mul_of_nonneg_right hl hlp.le]
  have hcut (d : ℕ) (hd : d ∈ range L) (s : ℕ) (hs : s ∈ band S) : d*s < K := by
    have hd' : (d:ℝ) < (K:ℝ) / (4*S) / 16 := Nat.lt_ceil.mp (mem_range.mp hd)
    rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ (by positivity)] at hd'
    have hs' : (s:ℝ) < 2*S := by exact_mod_cast (mem_Ico.mp (mem_filter.mp hs).1).2
    have he : (d:ℝ) * s < K := calc
      _ ≤ (d:ℝ) * (2*S) := mul_le_mul_of_nonneg_left hs'.le (Nat.cast_nonneg _)
      _ < K := by linarith only [hd', mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg S)]
    exact_mod_cast he
  unfold specCost
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (wave_sum_band hK hKS hcut w)
    (by positivity : 0 ≤ 4 / (L:ℝ)^2)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hscale (by positivity)

end Goldbach19.LiftGraph
