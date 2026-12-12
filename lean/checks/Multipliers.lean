import Goldbach19

/-! # Counting the small multiples of a point by a minimum over the actual hits

Take a hit q minimizing G = q s + M ‖q x‖. An integer determinant takes
at most 2G+1 values. For a fixed value the signed projection of a hit lies
in an interval of length 3Ms and its spacing is at least G. The radius s
can be any positive number and the height lower bound is only needed on hits.
-/

namespace Goldbach19.Multiplier

open ArcChoice Goldbach19.Additive AddCircle Finset

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- When the greatest index is removed, the upper endpoint shrinks by `d`.
Allowing `u ≤ v + d` covers the last step, when the remaining set is empty. -/
private theorem spaced_card {ι : Type*} [LinearOrder ι] (T : Finset ι) (y : ι → ℝ)
    {u v d : ℝ} (huv : u ≤ v + d) (hy : ∀ i ∈ T, u ≤ y i ∧ y i ≤ v)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, j < i → d ≤ y i - y j) :
    (T.card : ℝ) * d ≤ v - u + d := by
  induction T using Finset.induction_on_max generalizing v with
  | empty =>
    rw [card_empty, Nat.cast_zero, zero_mul]
    linarith
  | insert i T hlt ih =>
    have hi := hy i (mem_insert_self i T)
    have hrest : ∀ j ∈ T, u ≤ y j ∧ y j ≤ v - d := by
      intro j hj
      refine ⟨(hy j (mem_insert_of_mem hj)).1, ?_⟩
      linarith [hsep i (mem_insert_self i T) j (mem_insert_of_mem hj) (hlt j hj)]
    have h := ih (v := v - d) (by linarith) hrest fun m hm n hn =>
      hsep m (mem_insert_of_mem hm) n (mem_insert_of_mem hn)
    have hiT : i ∉ T := fun hmem => (hlt i hmem).false
    rw [card_insert_of_notMem hiT, Nat.cast_add, Nat.cast_one]
    linarith

/-- Integral determinants in a bounded interval with spaced fibres. -/
theorem packing (S : Finset ℕ) (z a : ℕ → ℝ) {G B : ℝ} (hg : 0 < G) (hb : 0 ≤ B)
    (hz : ∀ m ∈ S, ∃ k : ℤ, z m = (k:ℝ))
    (h1 : ∀ m ∈ S, |z m| ≤ G)
    (h2 : ∀ m ∈ S, -B ≤ a m ∧ a m ≤ 2*B)
    (h3 : ∀ m ∈ S, ∀ n ∈ S, n < m → z m = z n → G ≤ a m - a n) :
    (S.card:ℝ) * G ≤ (2*G+1)*(G+3*B) := by
  have classes : ((S.image z).card : ℝ) ≤ 2*G+1 := by
    have bounds : ∀ x ∈ S.image z, -G ≤ x ∧ x ≤ G := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
      exact abs_le.mp (h1 m hm)
    have gap : ∀ x ∈ S.image z, ∀ y ∈ S.image z, y < x → 1 ≤ x - y := by
      intro x hx y hy hlt
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
      obtain ⟨k, hk⟩ := hz m hm
      obtain ⟨l, hl⟩ := hz n hn
      rw [hk, hl] at hlt ⊢
      have h : l < k := by exact_mod_cast hlt
      exact_mod_cast (show (1 : ℤ) ≤ k - l by omega)
    linarith [spaced_card (S.image z) (fun x => x) (u := -G) (v := G) (d := 1)
      (by linarith) bounds gap]
  have fibre (t : ℝ) : ((S.filter fun i => z i = t).card : ℝ) * G ≤ G+3*B := by
    have h := spaced_card (S.filter fun i => z i = t) a (u := -B) (v := 2*B) (d := G)
      (by linarith) (fun i hi => h2 i (mem_filter.mp hi).1) (by
        intro m hm n hn hlt
        obtain ⟨hms, hmt⟩ := mem_filter.mp hm
        obtain ⟨hns, hnt⟩ := mem_filter.mp hn
        exact h3 m hms n hns hlt (hmt.trans hnt.symm))
    linarith
  have split : S.card = ∑ t ∈ S.image z, (S.filter fun i => z i = t).card :=
    card_eq_sum_card_fiberwise (f := z) fun _ hi => mem_image_of_mem z hi
  rw [split, Nat.cast_sum, sum_mul]
  calc
    _ ≤ ∑ _t ∈ S.image z, (G+3*B) := sum_le_sum fun t _ => fibre t
    _ = ((S.image z).card : ℝ) * (G+3*B) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right classes (by positivity)

/-- Equal determinants force a gap of at least the minimizing multiplier. -/
theorem spacing (x : AddCircle (1:ℝ)) (S : Finset ℕ) (e : ℕ → ℝ) {M s : ℝ}
    (hm : 0 < M) (hs : 0 < s)
    (he : ∀ k : ℕ, (e k : AddCircle (1:ℝ)) = k • x)
    (hn : ∀ k : ℕ, |e k| = ‖k • x‖)
    (hS : ∀ k : ℕ, k ∈ S ↔ 0 < k ∧ (k:ℝ) ≤ M ∧ |e k| ≤ s)
    {q : ℕ} (hq : q ∈ S)
    (hmin : ∀ k ∈ S, (q:ℝ)*s + M*|e q| ≤ (k:ℝ)*s + M*|e k|)
    {m n : ℕ} (hlt : n < m) (hz : (q:ℝ)*e m - m*e q = (q:ℝ)*e n - n*e q) :
    q ≤ m-n := by
  by_contra! hsmall
  obtain ⟨hqpos, hqM, hqs⟩ := (hS q).mp hq
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hqpos
  have hd : ((m - n : ℕ) : ℝ) < q := by exact_mod_cast hsmall
  have hdet : (q : ℝ) * (e m - e n) = ((m - n : ℕ) : ℝ) * e q := by
    rw [Nat.cast_sub hlt.le]
    linarith only [hz]
  have hdiff : |e m - e n| ≤ |e q| := by
    apply (mul_le_mul_iff_right₀ hqR).mp
    have ha := congrArg abs hdet
    have hd0 : 0 ≤ ((m - n : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [abs_mul, abs_mul, abs_of_pos hqR, abs_of_nonneg hd0] at ha
    exact ha.trans_le (mul_le_mul_of_nonneg_right hd.le (abs_nonneg _))
  -- The difference of the lifts represents the gap, even if it is not a shortest lift.
  have hgap : |e (m - n)| ≤ |e q| := calc
    |e (m - n)| = ‖((e m - e n : ℝ) : AddCircle (1 : ℝ))‖ := by
      rw [hn, sub_nsmul x hlt.le, ← sub_eq_add_neg, AddCircle.coe_sub, he, he]
    _ ≤ ‖e m - e n‖ := QuotientAddGroup.norm_mk_le_norm
    _ = |e m - e n| := Real.norm_eq_abs _
    _ ≤ |e q| := hdiff
  have hdS : m - n ∈ S :=
    (hS _).mpr ⟨Nat.sub_pos_of_lt hlt, hd.le.trans hqM, hgap.trans hqs⟩
  exact (hmin _ hdS).not_gt (add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_right hd hs) (mul_le_mul_of_nonneg_left hgap hm.le))

theorem integer_det (x : AddCircle (1:ℝ)) (q m : ℕ) :
    ∃ k : ℤ, (q:ℝ)*offset (m • x) - m*offset (q • x) = (k:ℝ) := by
  have h : (((q:ℝ)*offset (m • x) - m*offset (q • x) : ℝ) : AddCircle (1:ℝ)) = 0 := by
    rw [AddCircle.coe_sub, ← nsmul_eq_mul, ← nsmul_eq_mul, AddCircle.coe_nsmul,
      AddCircle.coe_nsmul, offset_coe, offset_coe, smul_comm, sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  exact ⟨k,by simpa using hk.symm⟩

theorem signed_sep {q m n : ℕ} {s M a b w : ℝ} (hq : 0 < q)
    (hm : 0 < M) (hs : 0 < s) (hd : q ≤ m-n)
    (hz : (q:ℝ)*a - m*w = (q:ℝ)*b - n*w) :
    (q:ℝ)*s + M*|w| ≤ (m*s + (if 0 ≤ w then M*a else -(M*a))) -
      (n*s + (if 0 ≤ w then M*b else -(M*b))) := by
  have hq' : 0 < (q:ℝ) := by positivity
  have h : (q:ℝ) ≤ (m:ℝ)-n := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show q+n ≤ m by omega)
  have ha := mul_le_mul_of_nonneg_right h hs.le
  split
  next hw =>
    rw [abs_of_nonneg hw]
    have hh : w ≤ a - b := by
      apply le_of_mul_le_mul_left _ hq'
      linarith only [hz,mul_le_mul_of_nonneg_right h hw]
    linarith only [ha,mul_le_mul_of_nonneg_left hh hm.le]
  next hw =>
    have hw' := le_of_not_ge hw
    rw [abs_of_nonpos hw']
    have hh : a - b ≤ w := by
      apply le_of_mul_le_mul_left _ hq'
      linarith only [hz,mul_le_mul_of_nonpos_right h hw']
    linarith only [ha,mul_le_mul_of_nonneg_left hh hm.le]

theorem count_arithmetic {M Y s H q d N : ℝ} (hm : 0 < M) (hs : 0 < s)
    (hy : 0 ≤ Y) (hh : 0 < H) (hq : 0 < q) (hq' : q ≤ M) (hd : 0 ≤ d)
    (hd' : d ≤ s) (hh' : H ≤ q + Y*d)
    (hc : N * (q*s+M*d) ≤ (2*(q*s+M*d)+1)*(q*s+M*d+3*(M*s))) :
    N ≤ 10*M*s+4*(M+Y*s)/H := by
  let G := q*s + M*d
  have hg : 0 < G := by unfold G; positivity
  have hu : G ≤ 2*(M*s) := by
    unfold G
    linarith only [mul_le_mul_of_nonneg_right hq' hs.le,mul_le_mul_of_nonneg_left hd' hm.le]
  have h1 : H ≤ M+Y*s := hh'.trans (add_le_add hq' (mul_le_mul_of_nonneg_left hd' hy))
  have h2 : M*s*H ≤ (M+Y*s)*G := by
    apply (mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ M*s)).trans
    unfold G
    nlinarith only [show 0 ≤ M*M*d by positivity, show 0 ≤ Y*s*q*s by positivity]
  have h3 : N*G ≤ 10*M*s*G + (G+3*M*s) := by
    change N*G ≤ (2*G+1)*(G+3*(M*s)) at hc
    nlinarith only [hc,mul_le_mul_of_nonneg_right hu hg.le]
  apply le_of_mul_le_mul_right _ hg
  rw [add_mul,div_mul_eq_mul_div]
  apply h3.trans
  exact add_le_add_right ((le_div_iff₀ hh).mpr (by
    linarith only [h2,mul_le_mul_of_nonneg_right h1 hg.le])) _

noncomputable def hits (x : AddCircle (1:ℝ)) (M s : ℝ) : Finset ℕ :=
  (Icc 1 ⌊M⌋₊).filter (fun k => ‖k • x‖ ≤ s)

theorem mem_hits {x : AddCircle (1:ℝ)} {M s : ℝ} (hm : 0 < M) (k : ℕ) :
    k ∈ hits x M s ↔ 0 < k ∧ (k:ℝ) ≤ M ∧ ‖k • x‖ ≤ s := by
  rw [hits,mem_filter,mem_Icc,Nat.le_floor_iff hm.le,and_assoc]
  rfl

theorem count_hits (x : AddCircle (1:ℝ)) {M s Y H : ℝ} (hm : 0 < M) (hs : 0 < s)
    (hy : 0 ≤ Y) (hh : 0 < H)
    (hl : ∀ k ∈ hits x M s, H ≤ (k:ℝ) + Y * ‖k • x‖) :
    ((hits x M s).card:ℝ) ≤ 10*M*s + 4*(M+Y*s)/H := by
  let S := hits x M s
  let e (m : ℕ) := offset (m • x)
  have he (k : ℕ) : (e k : AddCircle (1:ℝ)) = k • x := offset_coe _
  have hn (k : ℕ) : |e k| = ‖k • x‖ := offset_norm _
  have hS (k : ℕ) : k ∈ S ↔ 0 < k ∧ (k:ℝ) ≤ M ∧ |e k| ≤ s := by
    rw [hn]
    exact mem_hits hm k
  by_cases h : S.Nonempty
  · obtain ⟨q,hq,hmin⟩ := exists_min_image S (fun m => (m:ℝ)*s + M*|e m|) h
    obtain ⟨h0,h1,h2⟩ := (hS q).mp hq
    let z (m : ℕ) := (q:ℝ)*e m - m*e q
    let a (m : ℕ) := (m:ℝ)*s + (if 0 ≤ e q then M*e m else -(M*e m))
    have h0' : 0 < (q:ℝ) := by positivity
    have hlow := hl q hq
    rw [← hn] at hlow
    apply count_arithmetic hm hs hy hh h0' h1 (abs_nonneg (e q)) h2 hlow
    apply packing S z a (by positivity) (by positivity)
    · exact fun m _ => integer_det x q m
    · intro m hmem
      obtain ⟨_,hm1,hm2⟩ := (hS m).mp hmem
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul,abs_of_pos h0',abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
      exact add_le_add (mul_le_mul_of_nonneg_left hm2 h0'.le)
        (mul_le_mul_of_nonneg_right hm1 (abs_nonneg _))
    · intro m hmem
      obtain ⟨_,hm1,hm2⟩ := (hS m).mp hmem
      have hu := mul_le_mul_of_nonneg_right hm1 hs.le
      have hv := mul_le_mul_of_nonneg_left (abs_le.mp hm2).1 hm.le
      have hw := mul_le_mul_of_nonneg_left (abs_le.mp hm2).2 hm.le
      have ht : 0 ≤ (m:ℝ)*s := by positivity
      unfold a
      split <;> constructor <;> linarith only [hu,hv,hw,ht]
    · intro m _ n _ hlt hz
      exact signed_sep h0 hm hs (spacing x S e hm hs he hn hS hq hmin hlt hz) hz
  · change (S.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    positivity

variable {X i : ℕ} {t : AddCircle (1:ℝ)} {J : Finset ℕ} {V P δ : ℝ}

/-- Minimum height from the singleton contribution to the folded count. -/
theorem height_of_critical (hx : 0 < X) (hc : Critical X δ t J V P)
    (hi : i ∈ J) (q : ℕ) (hq : 0 < q) (hq' : q ≤ 4*X) :
    V^2 / ((X:ℝ)^(δ/4)*(4*(X:ℝ))) ≤
      (q:ℝ) + 4*(X:ℝ) * ‖q • (t + sample X i)‖ := by
  let s := ‖q • (t + sample X i)‖
  have h : i ∈ foldedSet X q t J s := mem_filter.mpr ⟨hi,le_rfl⟩
  have h1 : (1:ℝ) ≤ ((foldedSet X q t J s).card:ℝ) := by
    exact_mod_cast card_pos.mpr (show (foldedSet X q t J s).Nonempty from ⟨i,h⟩)
  apply (div_le_iff₀' (by positivity : 0 < (X:ℝ)^(δ/4)*(4*(X:ℝ)))).mpr
  exact (le_mul_of_one_le_left (sq_nonneg V) h1).trans
    (hc.2.2.2.2 q s hq hq' (norm_nonneg _))

/-- Second count in the collision argument, with the losses explicit. -/
theorem critical_multipliers (hx : 0 < X) (hv : 0 < V)
    (hc : Critical X δ t J V P) (hi : i ∈ J)
    {M s : ℝ} (hm : 0 < M) (hs : 0 < s) (hl : M ≤ 4*(X:ℝ)) :
    ((hits (t + sample X i) M s).card:ℝ) ≤
      10*M*s + 4*(M+4*(X:ℝ)*s) / (V^2 / ((X:ℝ)^(δ/4)*(4*(X:ℝ)))) := by
  apply count_hits _ hm hs (by positivity) (by positivity)
  intro q hq
  obtain ⟨h0,h1,_⟩ := (mem_hits hm q).mp hq
  exact height_of_critical hx hc hi q h0 (by exact_mod_cast h1.trans hl)

#check count_hits
#check critical_multipliers
#print axioms packing
#print axioms spacing
#print axioms integer_det
#print axioms signed_sep
#print axioms count_arithmetic
#print axioms mem_hits
#print axioms count_hits
#print axioms height_of_critical
#print axioms critical_multipliers

end Goldbach19.Multiplier
