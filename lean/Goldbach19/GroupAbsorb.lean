import Goldbach19.BilinearCount

/-! # Absorbing the diagonal for a group of factors

If the spacing condition fails, the amplification length is one. In that
case the bound on Z times H squared controls the diagonal at the given
height. Both cases then use the same estimate for the remaining row.
-/

namespace Goldbach19.Collision

private theorem group_off_diagonal {N v D Z R C : ℝ} (hn : 0 < N)
    (h : (N*v)^2 ≤ C*N*(N*diagonal D Z + 2*R))
    (hd : 16384*D^2 ≤ Z ∨ 2*C ≤ v^2) :
    N*v^2 ≤ 4*C*R := by
  apply le_of_mul_le_mul_left _ hn
  unfold diagonal at h
  split at h
  · linarith only [h, sq_nonneg (N*v)]
  next h' =>
    linarith only [h, mul_le_mul_of_nonneg_left (hd.resolve_left h') (sq_nonneg N)]

private theorem group_dense {x δ H Z v A : ℝ} (hx : 1 ≤ x) (hd : 0 < δ)
    (hh : 0 < H) (hz : 0 < Z) (ha : A^2*(2^160)^2 ≤ x^(δ/2))
    (hbig : Z*H^2 ≤ 2^163*x^(11/8:ℝ)) (hv : x^(11/16+δ/2) ≤ 2*v) :
    2*(524288*A^2*Z*H^2) ≤ v^2 := by
  have hx' := zero_lt_one.trans_le hx
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4 by norm_num)
  calc
    _ = 8*524288*A^2*(Z*H^2) := by ring
    _ ≤ 2^22*A^2*(2^163*x^(11/8:ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hbig
        (mul_pos hz (pow_pos hh 2)).le (by positivity)
    _ = A^2*(2^22*2^163)*x^(11/8:ℝ) := by
      rw [mul_comm (2^22:ℝ), ← mul_assoc, mul_assoc (A^2)]
    _ ≤ A^2*(2^160)^2*x^(11/8:ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg _)
    _ ≤ x^(δ/2)*x^(11/8:ℝ) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ ≤ (x^(11/16+δ/2))^2 := by
      rw [← Real.rpow_add hx', ← Real.rpow_mul_natCast hx'.le]
      apply Real.rpow_le_rpow_of_exponent_le hx
      push_cast
      linarith
    _ ≤ (2*v)^2 := pow_le_pow_left₀ (by positivity) hv 2
    _ = _ := by ring

/-- The observed height can itself pay for the diagonal, even when the
coarse bound for the two lengths is unavailable. -/
theorem group_absorb_at_height {x N v e R F T H Z δ : ℝ} {L : ℕ}
    (hx : 1 ≤ x) (hd : 0 < δ) (hn : 0 < N) (hv : 0 < v)
    (hh : 0 < H) (hz : 0 < Z) (he : N*v ≤ F*e) (hp : 0 ≤ F*T)
    (hb : e^2 ≤ 524288*Z*T^2*N*(H*L)^2*(N*diagonal (H*L) Z + 2*R))
    (hr : Z*(H*L)^2*R*v^2 ≤ 2^270*x^(27/8+δ/2))
    (hs : 16384*(H*L)^2 ≤ Z ∨ L = 1)
    (hbig : (Z*H^2 ≤ 2^163*x^(11/8:ℝ) ∧ x^(11/16+δ/2) ≤ 2*v) ∨
      2*(524288*(F*T)^2*Z*H^2) ≤ v^2)
    (hf : F*T*2^160 ≤ x^(δ/4)) :
    N*v^4 ≤ x*x^(19/8+δ) := by
  have hx' := zero_lt_one.trans_le hx
  have ha : (F*T)^2*(2^160)^2 ≤ x^(δ/2) := by
    have h := pow_le_pow_left₀ (mul_nonneg hp (by positivity)) hf 2
    rw [mul_pow, ← Real.rpow_mul_natCast hx'.le] at h
    convert h using 2
    push_cast
    ring
  let C := 524288*(F*T)^2*Z*(H*L)^2
  have hpair : (N*v)^2 ≤ C*N*(N*diagonal (H*L) Z + 2*R) := by
    apply (pow_le_pow_left₀ (mul_pos hn hv).le he 2).trans
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left hb (sq_nonneg F)).trans_eq
    unfold C
    ring
  have hdiag : 16384*(H*L)^2 ≤ Z ∨ 2*C ≤ v^2 := by
    rcases hs with h | rfl
    · exact Or.inl h
    · right
      simp only [C, Nat.cast_one, mul_one]
      exact hbig.elim (fun h => group_dense hx hd hh hz ha h.1 h.2) id
  have hc := group_off_diagonal hn hpair hdiag
  calc
    _ = N*v^2*v^2 := by ring
    _ ≤ 4*C*R*v^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = (4*524288)*(F*T)^2*(Z*(H*L)^2*R*v^2) := by unfold C; ring
    _ ≤ (4*524288)*(F*T)^2*(2^270*x^(27/8+δ/2)) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = (F*T)^2*(4*524288*2^270)*x^(27/8+δ/2) := by
      rw [mul_comm (4*524288:ℝ), ← mul_assoc, mul_assoc ((F*T)^2)]
    _ ≤ (F*T)^2*(2^160)^2*x^(27/8+δ/2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [show 270 = 135+135 from rfl, pow_add]
      norm_num
    _ ≤ x^(δ/2)*x^(27/8+δ/2) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hx', mul_comm x, ← Real.rpow_add_one hx'.ne']
      congr 1
      ring

theorem group_absorb {x N v e R F T H Z δ : ℝ} {L : ℕ}
    (hx : 1 ≤ x) (hd : 0 < δ) (hn : 0 < N) (hv : 0 < v)
    (hh : 0 < H) (hz : 0 < Z) (he : N*v ≤ F*e) (hp : 0 ≤ F*T)
    (hb : e^2 ≤ 524288*Z*T^2*N*(H*L)^2*(N*diagonal (H*L) Z + 2*R))
    (hr : Z*(H*L)^2*R*v^2 ≤ 2^270*x^(27/8+δ/2))
    (hs : 16384*(H*L)^2 ≤ Z ∨ L = 1)
    (hbig : Z*H^2 ≤ 2^163*x^(11/8:ℝ))
    (hv' : x^(11/16+δ/2) ≤ 2*v)
    (hf : F*T*2^160 ≤ x^(δ/4)) :
    N*v^4 ≤ x*x^(19/8+δ) := by
  exact group_absorb_at_height hx hd hn hv hh hz he hp hb hr hs (Or.inl ⟨hbig,hv'⟩) hf

end Goldbach19.Collision
