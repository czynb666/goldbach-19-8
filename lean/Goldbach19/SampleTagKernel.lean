import Goldbach19.ArcCoefficient
import Goldbach19.GridParseval
import Goldbach19.RepeatedLabels

/-! # A nonnegative kernel for the second moment at fixed prime label -/

namespace Goldbach19.Sample

open AddCircle Collision Finset
open scoped ComplexConjugate

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def tagKernel (L : ℕ) (z : AddCircle (1:ℝ)) : ℝ :=
  ‖∑ h ∈ range L, fourier (h:ℤ) z‖ ^ 2

noncomputable def tagMoment (J : Finset ℕ) (θ : ℕ → AddCircle (1:ℝ)) (d : ℕ) : ℝ :=
  ‖∑ i ∈ J, fourier (d:ℤ) (θ i)‖ ^ 2

theorem tagKernel_nonneg (L : ℕ) (z : AddCircle (1:ℝ)) : 0 ≤ tagKernel L z :=
  sq_nonneg _

/-- Starting at zero keeps every frequency strictly below `B/16`, even
when the kernel length has to be rounded up. -/
theorem tagKernel_lower {B : ℝ} (hB : 0 < B) {z : AddCircle (1:ℝ)} (hz : ‖z‖ ≤ 1/B) :
    (⌈B/16⌉₊:ℝ)^2 ≤ 4 * tagKernel ⌈B/16⌉₊ z := by
  let L := ⌈B/16⌉₊
  have herr : ‖∑ h ∈ range L, (fourier (h:ℤ) z - 1)‖ ≤ ∑ _h ∈ range L, (1/2:ℝ) := by
    refine norm_sum_le_of_le _ fun h hh => ?_
    have hh' : (h:ℝ) < B/16 := Nat.lt_ceil.mp (mem_range.mp hh)
    calc
      _ ≤ 2 * Real.pi * h * ‖z‖ := fourier_chord h z
      _ ≤ 2 * 4 * h * (1/B) := by gcongr; exact Real.pi_lt_four.le
      _ = 8 * (h:ℝ) / B := by ring
      _ ≤ 1/2 := (div_le_iff₀ hB).mpr (by linarith)
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at herr
  rw [norm_sub_rev] at herr
  have hl := (norm_sub_norm_le _ _).trans herr
  rw [Complex.norm_natCast] at hl
  have hl' : (L:ℝ)/2 ≤ ‖∑ h ∈ range L, fourier (h:ℤ) z‖ := by linarith
  change (L:ℝ)^2 ≤ 4 * ‖∑ h ∈ range L, fourier (h:ℤ) z‖ ^ 2
  linarith only [pow_le_pow_left₀ (by positivity) hl' 2]

private theorem char_sub (d : ℤ) (x y : AddCircle (1:ℝ)) :
    fourier d (x-y) = fourier d x * conj (fourier d y) := by
  rw [← fourier_neg, sub_eq_add_neg, fourier_apply, fourier_apply, fourier_apply,
    zsmul_add, smul_neg, neg_smul, toCircle_add, Circle.coe_mul]

private theorem kernel_cast (L : ℕ) (z : AddCircle (1:ℝ)) :
    (tagKernel L z : ℂ) = ∑ h ∈ range L, ∑ k ∈ range L, fourier ((h:ℤ)-k) z := by
  rw [tagKernel, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by rw [sub_eq_add_neg, fourier_add, fourier_neg]

private theorem moment_cast (J : Finset ℕ) (θ : ℕ → AddCircle (1:ℝ)) (d : ℤ) :
    ((‖∑ i ∈ J, fourier d (θ i)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ J, ∑ j ∈ J, fourier d (θ i - θ j) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => (char_sub d _ _).symm

private theorem gap_moment (J : Finset ℕ) (θ : ℕ → AddCircle (1:ℝ)) (p h k : ℕ) :
    ‖∑ i ∈ J, fourier ((h:ℤ)-k) (p • θ i)‖ ^ 2 = tagMoment J θ (Nat.dist h k * p) := by
  have he (d i : ℕ) : fourier (d:ℤ) (p • θ i) = fourier ((d*p:ℕ):ℤ) (θ i) := by
    rw [fourier_apply, fourier_apply, natCast_zsmul, natCast_zsmul, mul_smul]
  unfold tagMoment
  rcases le_total k h with hh | hh
  · rw [Nat.dist_eq_sub_of_le_right hh, ← Nat.cast_sub hh]
    simp_rw [he]
  · rw [Nat.dist_eq_sub_of_le hh, show (h:ℤ)-k = -((k-h:ℕ):ℤ) by omega]
    simp_rw [fourier_neg, he, ← map_sum, Complex.norm_conj]

/-- The squared kernel turns the ordered observation pairs into squared
Fourier sums. Both orientations of a gap have the same moment. -/
theorem tagKernel_expand (J : Finset ℕ) (θ : ℕ → AddCircle (1:ℝ)) (L p : ℕ) :
    (∑ i ∈ J, ∑ j ∈ J, tagKernel L (p • θ i - p • θ j)) =
      ∑ h ∈ range L, ∑ k ∈ range L, tagMoment J θ (Nat.dist h k * p) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, kernel_cast, ← gap_moment, moment_cast]
  simpa only [sum_product] using
    (sum_comm (s := J ×ˢ J) (t := range L ×ˢ range L) (f := fun i h =>
      fourier ((h.1:ℤ)-h.2) (p • θ i.1 - p • θ i.2)))

private theorem gap_row {L h : ℕ} (hh : h ∈ range L) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    (∑ k ∈ range L, f (Nat.dist h k)) ≤ f 0 + 2 * ∑ d ∈ (range L).erase 0, f d := by
  rw [← add_sum_erase _ _ hh, Nat.dist_eq_zero rfl]
  apply add_le_add le_rfl
  apply sum_repeated f _ _ (fun d _ => hf d)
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

theorem tagKernel_upper (J : Finset ℕ) (θ : ℕ → AddCircle (1:ℝ)) (L p : ℕ) :
    (∑ i ∈ J, ∑ j ∈ J, tagKernel L (p • θ i - p • θ j)) ≤
      (L:ℝ) * ((J.card:ℝ)^2 + 2 * ∑ d ∈ (range L).erase 0, tagMoment J θ (d*p)) := by
  rw [tagKernel_expand]
  have h := sum_le_sum (s := range L) fun _h hh =>
    gap_row hh (fun d => tagMoment J θ (d*p)) (fun _ => sq_nonneg _)
  have hz : tagMoment J θ 0 = (J.card:ℝ)^2 := by
    simp only [tagMoment, Nat.cast_zero, fourier_zero, sum_const, nsmul_eq_mul, mul_one,
      Complex.norm_natCast]
  simpa only [zero_mul, hz, sum_const, card_range, nsmul_eq_mul] using h

private theorem grid_swap (Y i d : ℕ) (t : AddCircle (1:ℝ)) :
    fourier (d:ℤ) (t + (((i:ℝ)/Y : ℝ) : AddCircle (1:ℝ))) =
      fourier (d:ℤ) t * fourier (i:ℤ) (((d:ℝ)/Y : ℝ) : AddCircle (1:ℝ)) := by
  have h : d • (((i:ℝ)/Y : ℝ) : AddCircle (1:ℝ)) =
      i • (((d:ℝ)/Y : ℝ) : AddCircle (1:ℝ)) := by
    rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul,
      ← mul_div_assoc, ← mul_div_assoc, mul_comm (d:ℝ)]
  simp only [fourier_apply, natCast_zsmul, smul_add, toCircle_add, Circle.coe_mul, h]

/-- Parseval for the indicator of a subset of the original grid. The common
translate contributes a unit factor at each frequency. -/
theorem tagMoment_grid {Y : ℕ} {J : Finset ℕ} (hY : 0 < Y) (hJ : J ⊆ range Y)
    (t : AddCircle (1:ℝ)) :
    (∑ d ∈ range Y, tagMoment J (fun i => t + (((i:ℝ)/Y : ℝ) : AddCircle (1:ℝ))) d) =
      (Y:ℝ) * J.card := by
  let w (i : ℕ) : ℂ := if i ∈ J then 1 else 0
  have hw : (∑ i ∈ range Y, ‖w i‖^2) = (J.card:ℝ) := by
    simp only [w, apply_ite norm, norm_one, norm_zero, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0),
      sum_ite_mem, inter_eq_right.mpr hJ, sum_const, nsmul_eq_mul, mul_one]
  rw [← hw, ← Boxes.parseval hY w 0]
  refine sum_congr rfl fun d _ => ?_
  unfold tagMoment
  simp only [grid_swap, ← mul_sum, norm_mul, show ‖fourier (d:ℤ) t‖ = 1 from Circle.norm_coe _,
    one_mul, zero_add, w, ite_mul, zero_mul, sum_ite_mem, inter_eq_right.mpr hJ]

end Goldbach19.Sample
