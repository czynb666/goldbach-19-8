import Goldbach19.Multipliers

/-! # Summation of the truncated reciprocal distance over multipliers -/

namespace Goldbach19.Multiplier

open Goldbach19.Additive ArcChoice ExtendedModel AddCircle Finset

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- A point at distance zero contributes W. -/
noncomputable def cap (W : ℝ) (x : AddCircle (1:ℝ)) : ℝ :=
  if ‖x‖ ≤ 1/W then W else 1/‖x‖

theorem cap_nonneg {W : ℝ} (hw : 0 < W) (x : AddCircle (1:ℝ)) : 0 ≤ cap W x := by
  unfold cap
  split <;> positivity

theorem cap_le {W : ℝ} (hw : 0 < W) (x : AddCircle (1:ℝ)) : cap W x ≤ W := by
  unfold cap
  split
  · exact le_rfl
  next h =>
    have hx := (by positivity : 0 < 1/W).trans (lt_of_not_ge h)
    exact (div_le_iff₀' hx).mpr ((div_lt_iff₀ hw).mp (lt_of_not_ge h)).le

theorem cap_step {W : ℝ} (hw : 0 < W) (x : AddCircle (1:ℝ)) :
    cap (W*2) x ≤ cap W x + if ‖x‖ ≤ 1/W then W else 0 := by
  by_cases h : ‖x‖ ≤ 1/W
  · apply (cap_le (by positivity) x).trans
    rw [cap,ite_eq_left h,ite_eq_left h]
    exact le_of_eq (by ring)
  have hn : ¬ ‖x‖ ≤ 1/(W*2) := fun he =>
    h (he.trans (one_div_le_one_div_of_le hw (by linarith)))
  simp only [cap,ite_eq_right h,ite_eq_right hn,add_zero,le_refl]

theorem partial_sum {W l r : ℕ} (hw : 0 < W) (hl : W ≤ l)
    (hr : l ≤ r) (hu : r ≤ 2*W) (x : AddCircle (1:ℝ)) :
    ‖∑ k ∈ Ico l r, (fourier 1 x)^k‖ ≤ cap W x := by
  have hf : ‖fourier 1 x‖ = 1 := by rw [fourier_one, Circle.norm_coe]
  unfold cap
  split
  · apply (norm_sum_le _ _).trans
    simp only [norm_pow,hf,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico]
    exact_mod_cast (show r-l ≤ W by omega)
  next h =>
    have hx := (by positivity : 0 < 1/(W:ℝ)).trans (lt_of_not_ge h)
    have hd : 4*‖x‖ ≤ ‖fourier 1 x - 1‖ := by
      have hh : |offset x| ≤ 1/2 := coordinate_half _ _
      simpa only [offset_norm,offset_coe] using chord hh
    have ha : ‖∑ k ∈ Ico l r, (fourier 1 x)^k‖ * ‖fourier 1 x - 1‖ ≤ 2 := by
      rw [← norm_mul,geom_sum_Ico_mul _ hr]
      apply (norm_sub_le _ _).trans
      norm_num [norm_pow]
    apply (le_div_iff₀ hx).mpr
    linarith only [ha,mul_le_mul_of_nonneg_left hd
      (norm_nonneg (∑ k ∈ Ico l r, (fourier 1 x)^k))]

variable {X i : ℕ} {t : AddCircle (1:ℝ)} {J : Finset ℕ} {V P δ : ℝ}

theorem cap_sum (hx : 0 < X) (hv : 0 < V) (hc : Critical X δ t J V P) (hi : i ∈ J)
    {N : ℕ} (hn : 0 < N) (hn' : N ≤ 4*X) {B : ℝ} (b : ℕ)
    (hb : (N:ℝ) * 2^b ≤ B) :
    (∑ m ∈ Icc 1 N, cap (2^b) (m • (t + sample X i))) ≤
      (b+1:ℝ) * (10*N + 4*(B+4*(X:ℝ)) / (V^2 / ((X:ℝ)^(δ/4)*(4*X)))) := by
  let x := t + sample X i
  let H := V^2 / ((X:ℝ)^(δ/4)*(4*X))
  let A := 10*(N:ℝ) + 4*(B+4*(X:ℝ))/H
  have hH : 0 < H := by unfold H; positivity
  have hB : 0 ≤ B := (by positivity : 0 ≤ (N:ℝ)*2^b).trans hb
  change (∑ m ∈ Icc 1 N, cap (2^b) (m • x)) ≤ (b+1:ℝ)*A
  induction b with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul,pow_zero]
    apply (sum_le_sum (s := Icc 1 N) (fun m _ => cap_le one_pos (m • x))).trans
    rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,show N+1-1=N by omega]
    unfold A
    linarith [show 0 ≤ 4*(B+4*(X:ℝ))/H by positivity]
  | succ b ih =>
    let W : ℝ := 2^b
    have hw : 0 < W := by unfold W; positivity
    have hb' : (N:ℝ)*W ≤ B := by
      rw [pow_succ] at hb
      unfold W
      linarith [show 0 ≤ (N:ℝ)*2^b by positivity]
    have hc' : ((hits x N (1/W)).card:ℝ) ≤
        10*N*(1/W) + 4*(N+4*(X:ℝ)*(1/W))/H :=
      critical_multipliers hx hv hc hi (by positivity) (by positivity) (by exact_mod_cast hn')
    have ha : ((hits x N (1/W)).card:ℝ) * W ≤ A := by
      apply (mul_le_mul_of_nonneg_right hc' hw.le).trans
      have he : (10*N*(1/W) + 4*(N+4*(X:ℝ)*(1/W))/H)*W =
          10*N + 4*((N:ℝ)*W+4*(X:ℝ))/H := by field_simp
      rw [he]
      unfold A
      gcongr
    have hs : (∑ m ∈ Icc 1 N, if ‖m • x‖ ≤ 1/W then W else 0) ≤ A := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      simpa only [hits,Nat.floor_natCast] using ha
    rw [pow_succ]
    apply (sum_le_sum (fun m _ => cap_step hw (m • x))).trans
    rw [sum_add_distrib]
    apply (add_le_add (ih hb') hs).trans_eq
    push_cast
    ring

end Goldbach19.Multiplier
