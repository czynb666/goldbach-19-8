import Goldbach19.SampleTable

/-! # Reduced rational images of prime observations

The additive order records the reduced denominator. In a collision of two
ordered observations, both cross products are below the first order, so
equality modulo this order is already equality of natural numbers.
-/

namespace Goldbach19.Sample

open AddCircle Finset Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

noncomputable def ratPoint (q c : ℕ → ℕ) (i : ℕ) : AddCircle (1:ℝ) :=
  ((c i : ℝ) / q i : ℝ)

noncomputable def ratImage (q c : ℕ → ℕ) (w : ℕ × ℕ) : AddCircle (1:ℝ) :=
  w.2 • ratPoint q c w.1

variable {S i j p r p' r' : ℕ} {q c : ℕ → ℕ} {w z : ℕ × ℕ}

theorem ratPoint_order (hq : 0 < q i) (hc : (c i).Coprime (q i)) :
    addOrderOf (ratPoint q c i) = q i := by
  simpa only [ratPoint, mul_one] using
    (AddCircle.addOrderOf_div_of_gcd_eq_one (p := (1:ℝ)) hq hc.gcd_eq_one)

theorem ratImage_order_of_not_dvd (hq : 0 < q w.1) (hc : (c w.1).Coprime (q w.1))
    (hp : w.2.Prime) (hd : ¬ w.2 ∣ q w.1) : addOrderOf (ratImage q c w) = q w.1 := by
  rw [ratImage, addOrderOf_nsmul' _ hp.ne_zero, ratPoint_order hq hc,
    (hp.coprime_iff_not_dvd.mpr hd).symm.gcd_eq_one, Nat.div_one]

theorem ratImage_order_of_dvd (hq : 0 < q w.1) (hc : (c w.1).Coprime (q w.1))
    (hp : 0 < w.2) (hd : w.2 ∣ q w.1) : addOrderOf (ratImage q c w) = q w.1 / w.2 := by
  rw [ratImage, addOrderOf_nsmul' _ hp.ne', ratPoint_order hq hc, Nat.gcd_eq_right hd]

theorem rat_nondiv_den_eq (hw : 0 < q w.1) (hwc : (c w.1).Coprime (q w.1))
    (hz : 0 < q z.1) (hzc : (c z.1).Coprime (q z.1))
    (hp : w.2.Prime) (hr : z.2.Prime) (hd : ¬ w.2 ∣ q w.1) (he : ¬ z.2 ∣ q z.1)
    (h : ratImage q c w = ratImage q c z) : q w.1 = q z.1 := by
  exact (ratImage_order_of_not_dvd hw hwc hp hd).symm.trans
    ((congrArg addOrderOf h).trans (ratImage_order_of_not_dvd hz hzc hr he))

/-- In the divisible class the image and the tag recover the original denominator. -/
theorem rat_div_den_eq (hw : 0 < q w.1) (hwc : (c w.1).Coprime (q w.1))
    (hz : 0 < q z.1) (hzc : (c z.1).Coprime (q z.1))
    (hp : 0 < w.2) (hd : w.2 ∣ q w.1) (he : z.2 ∣ q z.1)
    (h : ratImage q c w = ratImage q c z) (ht : w.2 = z.2) : q w.1 = q z.1 := by
  calc
    q w.1 = addOrderOf (ratImage q c w) * w.2 := by
      rw [ratImage_order_of_dvd hw hwc hp hd, Nat.div_mul_cancel hd]
    _ = addOrderOf (ratImage q c z) * z.2 := by rw [h, ht]
    _ = q z.1 := by rw [ratImage_order_of_dvd hz hzc (ht ▸ hp) he, Nat.div_mul_cancel he]

/-- Multiplication by a nondividing prime can be cancelled on the common grid. -/
theorem rat_nondiv_cancel (hw : 0 < q w.1) (hwc : (c w.1).Coprime (q w.1))
    (hz : 0 < q z.1) (hzc : (c z.1).Coprime (q z.1))
    (hp : w.2.Prime) (hr : z.2.Prime) (hd : ¬ w.2 ∣ q w.1) (he : ¬ z.2 ∣ q z.1)
    (h : ratImage q c w = ratImage q c z) (ht : w.2 = z.2) :
    ratPoint q c w.1 = ratPoint q c z.1 := by
  have hq := rat_nondiv_den_eq hw hwc hz hzc hp hr hd he h
  apply sub_eq_zero.mp
  apply AddMonoid.addOrderOf_eq_one_iff.mp
  apply Nat.eq_one_of_dvd_coprimes (hp.coprime_iff_not_dvd.mpr hd)
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, smul_sub, sub_eq_zero]
    unfold ratImage at h
    rwa [← ht] at h
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, smul_sub, sub_eq_zero]
    exact (addOrderOf_dvd_iff_nsmul_eq_zero.mp (ratPoint_order hw hwc).dvd).trans
      (addOrderOf_dvd_iff_nsmul_eq_zero.mp ((ratPoint_order hz hzc).trans hq.symm).dvd).symm

private theorem rat_cross_lt (hp : p ∈ band S) (hr : r ∈ band S) : p * r < 4*S^2 := by
  have hu := (mem_Ico.mp (mem_filter.mp hp).1).2
  have hv := (mem_Ico.mp (mem_filter.mp hr).1).2
  exact (Nat.mul_lt_mul_of_lt_of_lt hu hv).trans_eq (by ring)

/-- Only the first point needs a large order. The two collisions need not
occur in the same cell as one another. -/
theorem rat_pair_unique (hsize : 4*S^2 < q i) (hc : (c i).Coprime (q i))
    (hp : p ∈ band S) (hr : r ∈ band S) (hp' : p' ∈ band S) (hr' : r' ∈ band S)
    (hne : p ≠ r) (h : ratImage q c (i,p) = ratImage q c (j,r))
    (h' : ratImage q c (i,p') = ratImage q c (j,r')) : p = p' ∧ r = r' := by
  have ho := ratPoint_order (Nat.zero_le _ |>.trans_lt hsize) hc
  change p • ratPoint q c i = r • ratPoint q c j at h
  change p' • ratPoint q c i = r' • ratPoint q c j at h'
  have hmul : (r' * p) • ratPoint q c i = (r * p') • ratPoint q c i := by
    rw [mul_smul, mul_smul, h, h', smul_comm r' r]
  have heq : r' * p = r * p' := by
    refine nsmul_injOn_Iio_addOrderOf ?_ ?_ hmul
    · rw [Set.mem_Iio, ho]
      exact (rat_cross_lt hr' hp).trans hsize
    · rw [Set.mem_Iio, ho]
      exact (rat_cross_lt hr hp').trans hsize
  have hpp := (mem_filter.mp hp).2
  have hrp := (mem_filter.mp hr).2
  have hd : p ∣ r * p' := heq ▸ dvd_mul_left p r'
  have he : p = p' := (Nat.prime_dvd_prime_iff_eq hpp (mem_filter.mp hp').2).mp
    ((hpp.dvd_mul.mp hd).resolve_left fun hpr => hne ((Nat.prime_dvd_prime_iff_eq hpp hrp).mp hpr))
  rw [← he] at heq
  exact ⟨he, (mul_right_cancel₀ hpp.ne_zero heq).symm⟩

/-- Local data for a distinct nondividing collision, including injectivity
of the projection to the ordered pair of observations. -/
theorem rat_nondiv_collision (hsize : 4*S^2 < q w.1) (hwc : (c w.1).Coprime (q w.1))
    (hz : 0 < q z.1) (hzc : (c z.1).Coprime (q z.1))
    (hp : w.2 ∈ band S) (hr : z.2 ∈ band S) (hd : ¬ w.2 ∣ q w.1) (he : ¬ z.2 ∣ q z.1)
    (hne : w ≠ z) (h : ratImage q c w = ratImage q c z) (hinj : w.2 = z.2 → w.1 = z.1) :
    q w.1 = q z.1 ∧ w.2 ≠ z.2 ∧
      ∀ a ∈ band S, ∀ b ∈ band S, ratImage q c (w.1,a) = ratImage q c (z.1,b) →
        w.2 = a ∧ z.2 = b := by
  have ht : w.2 ≠ z.2 := fun e => hne (Prod.ext (hinj e) e)
  refine ⟨rat_nondiv_den_eq ((Nat.zero_le _).trans_lt hsize) hwc hz hzc
    (mem_filter.mp hp).2 (mem_filter.mp hr).2 hd he h, ht, ?_⟩
  exact fun _ ha _ hb h' => rat_pair_unique hsize hwc hp hr ha hb ht h h'

/-- A denominator below `S^(k+1)` has at most `k` different prime tags in the band. -/
theorem rat_band_dvd_card {d k : ℕ} (hd : 0 < d) (hsize : d < S^(k+1)) :
    ((band S).filter fun p => p ∣ d).card ≤ k := by
  have hS : 0 < S := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hsize
  let T := (band S).filter fun p => p ∣ d
  have hm (p) (hp : p ∈ T) : p ∈ band S := (mem_filter.mp hp).1
  have hprod : ∏ p ∈ T, p ∣ d := Finset.prod_primes_dvd d
    (fun p hp => (mem_filter.mp (hm p hp)).2.prime) (fun _ hp => (mem_filter.mp hp).2)
  have hl : S^T.card ≤ ∏ p ∈ T, p := pow_card_le_prod T (fun p => p) S
    (fun p hp => (mem_Ico.mp (mem_filter.mp (hm p hp)).1).1)
  by_contra! hn
  exact hsize.not_ge ((Nat.pow_le_pow_right hS hn).trans (hl.trans (Nat.le_of_dvd hd hprod)))

theorem rat_band_dvd_card_two {d Q : ℕ} (hd : 0 < d) (hq : d ≤ Q) (hQ : Q < S^3) :
    ((band S).filter fun p => p ∣ d).card ≤ 2 :=
  rat_band_dvd_card hd (hq.trans_lt hQ)

end Goldbach19.Sample
