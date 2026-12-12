import Goldbach19.PrimeProduct
import Goldbach19.WidthGap

/-! # The remaining case when the short product exceeds the coarse threshold -/

namespace Goldbach19.PrimeCut

open Boxes Finset

variable {X K A D k a : ℕ} {z : Tag} {c : Bool × ℕ}

theorem member_window (hk : 1 < K) (ha : K^2 < A) (hz : z ∈ slice K (atomBand A) c) :
    original z ∈ atomBand A ∧ Stop K (original z) z.1 z.2.1 z.2.2 ∧
    K ≤ shortPart z ∧ shortPart z < 2*A ∧
    2^c.2 ≤ shortPart z ∧ shortPart z < 2*2^c.2 := by
  have hu (m : ℕ) (hm : m ∈ atomBand A) : K^2 < m := ha.trans_le (mem_Ico.mp hm).1
  obtain ⟨hm,he⟩ := mem_filter.mp hz
  obtain ⟨ho,hs⟩ := (mem_records hk hu z).mp hm
  obtain ⟨hl,hr⟩ := short_range (z:=z) hk (hu _ ho) hs
  refine ⟨ho,hs,hl,hr.trans_lt (mem_Ico.mp ho).2,?_⟩
  rw [← he]
  have h0 := (Nat.zero_lt_of_lt (hk.trans_le hl)).ne'
  exact ⟨Nat.pow_log_le_self 2 h0, by
    change shortPart z < 2*2^(Nat.log 2 (shortPart z))
    rw [mul_comm, ← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _⟩

theorem slice_width (hk : 1 < (2:ℕ)^k) (ha : ((2:ℕ)^k)^2 < 2^a)
    (hs : (slice (2^k) (atomBand (2^a)) c).Nonempty) :
    (2:ℕ)^k ≤ 2^c.2 ∧ (2:ℕ)^c.2 ≤ 2^a ∧ (2:ℕ)^c.2 ∣ 2^a := by
  obtain ⟨z,hz⟩ := hs
  obtain ⟨_,_,hl,hr,_,_⟩ := member_window hk ha hz
  have he : Nat.log 2 (shortPart z) = c.2 := congrArg Prod.snd (mem_filter.mp hz).2
  have hl' := Nat.le_log_of_pow_le (by decide : 1 < 2) hl
  have hr' : Nat.log 2 (shortPart z) < a+1 :=
    Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero _) (by rw [pow_succ,mul_comm]; exact hr)
  rw [he] at hl' hr'
  exact ⟨Nat.pow_le_pow_right (by decide) hl',Nat.pow_le_pow_right (by decide)
    (Nat.le_of_lt_succ hr'),pow_dvd_pow _ (Nat.le_of_lt_succ hr')⟩

theorem internal_width (hk : 1 < K) (ha : K^2 < A)
    (hz : z ∈ slice K (atomBand A) c) (hb : 1 < z.2.2) :
    ((2:ℕ)^c.2)^2 < 2*A*K := by
  obtain ⟨ho,hs,_,_,hl,_⟩ := member_window hk ha hz
  rw [shortPart,ite_eq_right hb.ne'] at hl
  apply (Nat.pow_le_pow_left hl 2).trans_lt
  apply (internal_small hb hs).trans
  rw [mul_comm K]
  exact Nat.mul_lt_mul_of_pos_right (mem_Ico.mp ho).2 (Nat.zero_lt_of_lt hk)

theorem large_slice_prime (hx : 0 < X) (hk : 1 < K) (ha : K^2 < A)
    (hz : z ∈ slice K (atomBand A) c)
    (hscale : 2*(A:ℝ)*K*(D:ℝ)^2 < (4*(X:ℝ))^(3/4:ℝ))
    (hlarge : 2*(X:ℝ)^(3/8:ℝ) < (2:ℝ)^c.2*D) :
    z.2.2 = 1 ∧ shortPart z = z.2.1 ∧ z.2.1.Prime ∧
      longPart z = z.1 ∧ 0 < z.1 ∧ z.1 < K ∧ K < z.2.1 := by
  obtain ⟨ho,hs,_,_,_,_⟩ := member_window hk ha hz
  have hm := ha.trans_le (mem_Ico.mp ho).1
  have hb : z.2.2 = 1 := by
    by_contra h
    have hb' : 1 < z.2.2 := lt_of_le_of_ne hs.2.2.2.1 (Ne.symm h)
    have hq : ((2:ℝ)^c.2)^2 ≤ 2*A*K := by exact_mod_cast (internal_width hk ha hz hb').le
    have ht : (threshold X ^ 3)^2 = (4*(X:ℝ))^(3/4:ℝ) := by
      unfold threshold
      rw [← pow_mul, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 4*(X:ℝ))]
      norm_num
    have hh := (threshold_bounds hx).2.2.2.trans_lt hlarge
    have hq' := pow_le_pow_left₀ (by unfold threshold; positivity) hh.le 2
    rw [ht, mul_pow] at hq'
    exact hscale.not_ge (hq'.trans (mul_le_mul_of_nonneg_right hq (sq_nonneg _)))
  have hs' : Stop K (original z) z.1 z.2.1 1 := by
    exact hb ▸ hs
  obtain ⟨he,hj,hk',hp⟩ := (stop_last hk hm).mp hs'
  exact ⟨hb,by simp [shortPart,hb],hp,by simp [longPart,hb],hj,hk',
    last_prime_large hm he hk'⟩

end Goldbach19.PrimeCut
