import Goldbach19.PrimeScales

/-! # A power of two for the first prime prefix

Choose the least dyadic multiple of the second width whose fourth power
reaches the full product length. This includes equality at a power of two. -/

namespace Goldbach19.PrimeCut

theorem dyadic_multiple {D M : ℕ} (hd : 0 < D) (hm : D^4 < M) :
    ∃ k : ℕ, M ≤ (2^k*D)^4 ∧ (2^k*D)^4 < 16*M := by
  have he : ∃ k : ℕ, M ≤ (2^k*D)^4 := by
    have h : M ≤ 2^M*D := (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_right _ hd)
    exact ⟨M,h.trans (le_self_pow₀ (by positivity : 0 < 2^M*D) (by decide))⟩
  have hmin := Nat.find_spec he
  have hpos : 0 < Nat.find he := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero,one_mul] at hmin
    exact hm.not_ge hmin
  have hp := lt_of_not_ge (Nat.find_min he (Nat.sub_lt hpos (by decide : 0 < 1)))
  refine ⟨_,hmin,?_⟩
  calc
    (2^(Nat.find he)*D)^4 = 16*(2^(Nat.find he-1)*D)^4 := by
      have h : 2^Nat.find he = (2:ℕ)^(Nat.find he-1) * 2 :=
        (congrArg (fun n => (2:ℕ)^n) (Nat.sub_add_cancel hpos).symm).trans (pow_succ _ _)
      rw [h]
      ring
    _ < 16*M := Nat.mul_lt_mul_of_pos_left hp (by decide)

theorem integer_scales {A D M : ℕ} {Y : ℝ} (hy : 2^48 ≤ Y)
    (ha : 0 < A) (had : A ≤ D) (hm : (M:ℝ) < Y) (hsize : A*D^4 ≤ M)
    (hpair : Y^(3/8:ℝ) < (A:ℝ)*D) (hsmall : D^4 < M) :
    ∃ k : ℕ, 1 < (2:ℕ)^k ∧ ((2:ℕ)^k)^2 < A ∧ M ≤ (2^k*D)^4 ∧
      2*(A:ℝ)*2^k*(D:ℝ)^2 < Y^(3/4:ℝ) := by
  have hd := ha.trans_le had
  obtain ⟨k,hk,hk'⟩ := dyadic_multiple hd hsmall
  have hd' : 0 < (D:ℝ) := by positivity
  have h := prime_scales (A:=A) (D:=D) (L:=(2:ℝ)^k*D) hy
    (by exact_mod_cast ha) (by exact_mod_cast had) hm (by exact_mod_cast hsize)
    hpair (by exact_mod_cast hsmall) (by positivity) (by exact_mod_cast hk) (by exact_mod_cast hk')
  rw [mul_div_cancel_right₀ _ hd'.ne'] at h
  exact ⟨k, by exact_mod_cast h.1, by exact_mod_cast h.2.1, hk, h.2.2⟩

end Goldbach19.PrimeCut
