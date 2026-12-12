import Goldbach19.PathArithmetic

/-! # Counting positive denominators at a fixed lifted vertex -/

namespace Goldbach19.RichDen

open Finset

noncomputable def W (A α : ℝ) (q h : ℤ) : ℝ :=
  (q : ℝ) + |A * ((q : ℝ) * α - h)|

variable {A α L P S Y : ℝ} {q h k u d : ℤ}

theorem le_W (A α : ℝ) (q h : ℤ) : (q : ℝ) ≤ W A α q h :=
  le_add_of_nonneg_right (abs_nonneg _)

theorem W_pos (A α : ℝ) (h : ℤ) (hq : 0 < q) : 0 < W A α q h :=
  lt_of_lt_of_le (by exact_mod_cast hq) (le_W ..)

theorem W_mul (A α : ℝ) (q h : ℤ) (hd : 0 < d) :
    W A α (q * d) (h * d) = W A α q h * d := by
  unfold W
  push_cast
  rw [show A * (q * (d : ℝ) * α - h * (d : ℝ)) = A * (q * α - h) * d by ring,
    abs_mul, abs_of_pos (show 0 < (d : ℝ) by exact_mod_cast hd), add_mul]

/-- The determinant is charged to the product of the two actual budgets. -/
theorem det_bound (hA : 0 < A) (α : ℝ) (hk : 0 < k) (hq : 0 < q) (u h : ℤ) :
    A * |((k * h - u * q : ℤ) : ℝ)| ≤ W A α k u * W A α q h := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  conv_lhs => rw [← abs_of_pos hA, ← abs_mul]
  push_cast
  rw [show A * (k * (h : ℝ) - u * (q : ℝ)) =
    q * (A * (k * α - u)) - k * (A * (q * α - h)) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul (q : ℝ), abs_mul (k : ℝ), abs_of_pos hq', abs_of_pos hk']
  unfold W
  nlinarith only [mul_nonneg hk'.le hq'.le,
    mul_nonneg (abs_nonneg (A * (k * α - u))) (abs_nonneg (A * (q * α - h)))]

private theorem int_zero {z : ℤ} (hA : 0 < A) (hz : A * |(z : ℝ)| < A) : z = 0 := by
  have h1 : |(z : ℝ)| < 1 := (mul_lt_mul_iff_right₀ hA).mp (by simpa using hz)
  have : |z| < 1 := by exact_mod_cast h1
  obtain ⟨_, _⟩ := abs_lt.mp this
  omega

/-- At most one numerator at a fixed denominator in a strip of width less than one. -/
theorem numerator_unique (hA : 0 < A) (hn : 2 * L < A) (hq : 0 < q)
    (hw : W A α q h ≤ L) (hw' : W A α q u ≤ L) : h = u := by
  apply sub_eq_zero.mp
  apply int_zero hA
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  conv_lhs => rw [← abs_of_pos hA, ← abs_mul, Int.cast_sub]
  rw [show A * ((h : ℝ) - u) = A * (q * α - u) - A * (q * α - h) by ring]
  apply lt_of_le_of_lt (abs_sub _ _)
  unfold W at hw hw'
  linarith

/-- Reduction is also used for the first projection in the fixed-row count. -/
theorem reduce (hq : 0 < q) (h : ℤ) :
    ∃ d k u : ℤ, 0 < d ∧ 0 < k ∧ IsCoprime k u ∧ q = k * d ∧ h = u * d := by
  obtain ⟨g, a, b, hg, hab, ha, hb⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left h hq.ne')
  have hg' : 0 < (g : ℤ) := by exact_mod_cast hg
  refine ⟨g, a, b, hg', ?_, Int.isCoprime_iff_gcd_eq_one.mpr hab, ha, hb⟩
  apply (mul_lt_mul_iff_left₀ hg').mp
  simpa only [zero_mul, ← ha] using hq

/-- In a strip of `d` consecutive blocks of length `k`, the block number and
the determinant against the primitive reference determine the denominator. -/
private theorem block_inj {a b c e : ℤ} (hk : 0 < k) (hku : IsCoprime k u)
    (hb : (a - 1) / k = (c - 1) / k) (he : k * b - u * a = k * e - u * c) : a = c := by
  obtain ⟨m, ⟨hm, _⟩, _⟩ := PathArithmetic.determinant_fiber hku he
  have ha := (Int.le_ediv_iff_mul_le hk).mp (le_refl ((a - 1) / k))
  have hc := (Int.le_ediv_iff_mul_le hk).mp hb.le
  have ha' := (Int.ediv_lt_iff_lt_mul hk).mp (show (a - 1) / k < (a - 1) / k + 1 by omega)
  have hc' := (Int.ediv_lt_iff_lt_mul hk).mp (show (c - 1) / k < (a - 1) / k + 1 by omega)
  rw [add_mul, one_mul] at ha' hc'
  have : a - c = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (show k ∣ a - c from ⟨m, hm⟩)
    (by omega)
  omega

private theorem card_blocks (T : Finset ℤ) (f : ℤ → ℤ) (hA : 0 < A)
    (hd : 0 < d) (hk : 0 < k) (hku : IsCoprime k u) (href : W A α k u * d ≤ L)
    (ht : ∀ q ∈ T, 0 < q ∧ q ≤ k * d ∧ W A α q (f q) ≤ L) :
    (T.card : ℝ) ≤ d + 2 * L ^ 2 / A := by
  let R := L ^ 2 / (A * d)
  let F (q : ℤ) := ((q - 1) / k, k * f q - u * q)
  let box := Ico (0 : ℤ) d ×ˢ Icc (-⌊R⌋) ⌊R⌋
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hR : 0 ≤ R := by unfold R; positivity
  have hm : Set.MapsTo F (T : Set ℤ) (box : Set (ℤ × ℤ)) := by
    intro q hq
    obtain ⟨hq0, hq1, hw⟩ := ht q hq
    apply mem_product.mpr
    refine ⟨mem_Ico.mpr ⟨(Int.le_ediv_iff_mul_le hk).mpr (by omega),
      (Int.ediv_lt_iff_lt_mul hk).mpr (by rw [mul_comm d]; omega)⟩, ?_⟩
    apply mem_Icc.mpr
    apply abs_le.mp
    apply Int.le_floor.mpr
    change ((|k * f q - u * q| : ℤ) : ℝ) ≤ R
    rw [Int.cast_abs]
    apply (le_div_iff₀ (mul_pos hA hd')).mpr
    calc
      _ = A * |((k * f q - u * q : ℤ) : ℝ)| * d := by ring
      _ ≤ W A α k u * W A α q (f q) * d :=
        mul_le_mul_of_nonneg_right (det_bound hA α hk hq0 u (f q)) hd'.le
      _ = (W A α k u * d) * W A α q (f q) := by ring
      _ ≤ L ^ 2 := by
        rw [sq]
        exact mul_le_mul href hw (W_pos _ _ _ hq0).le ((W_pos _ _ _ hq0).le.trans hw)
  have hi : Set.InjOn F (T : Set ℤ) := by
    intro a _ c _ he
    exact block_inj hk hku (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hf : 0 ≤ ⌊R⌋ := Int.floor_nonneg.mpr hR
  have hbox : (box.card : ℤ) = d * (1 + 2 * ⌊R⌋) := by
    unfold box
    rw [card_product, Nat.cast_mul, Int.card_Ico_of_le _ _ hd.le, Int.card_Icc_of_le _ _ (by omega)]
    ring
  have ht' : (T.card : ℤ) ≤ d * (1 + 2 * ⌊R⌋) := hbox ▸
    Nat.cast_le.mpr (card_le_card_of_injOn F hm hi)
  calc
    (T.card : ℝ) ≤ d * (1 + 2 * (⌊R⌋ : ℝ)) := by exact_mod_cast ht'
    _ ≤ d * (1 + 2 * R) := by gcongr; exact Int.floor_le R
    _ = _ := by unfold R; field_simp

/-- (22), including nonreduced numerators. No uniqueness or cutoff `L < B/2`
is needed: one arbitrary witness per denominator suffices. -/
theorem card_denominators (T : Finset ℤ) (hA : 0 < A) (hP : 0 < P) (hL : 0 ≤ L)
    (height : ∀ k u : ℤ, 0 < k → P / 3 ≤ W A α k u)
    (ht : ∀ q ∈ T, 0 < q ∧ ∃ h : ℤ, W A α q h ≤ L) :
    (T.card : ℝ) ≤ 3 * L / P + 2 * L ^ 2 / A := by
  rcases T.eq_empty_or_nonempty with he | hn
  · rw [he, card_empty, Nat.cast_zero]; positivity
  choose! f hf using fun q hq => (ht q hq).2
  let r := T.max' hn
  have hr : r ∈ T := T.max'_mem hn
  obtain ⟨d, k, u, hd, hk, hku, hrd, hfd⟩ := reduce (ht r hr).1 (f r)
  have href : W A α k u * d ≤ L := by
    rw [← W_mul _ _ _ _ hd, ← hrd, ← hfd]
    exact hf r hr
  have hdL : (d : ℝ) ≤ 3 * L / P := by
    apply (le_div_iff₀ hP).mpr
    have hh := mul_le_mul_of_nonneg_right (height k u hk) (show 0 ≤ (d : ℝ) by positivity)
    linarith only [hh, href]
  refine (card_blocks T f hA hd hk hku href ?_).trans (add_le_add_left hdL _)
  intro q hq
  exact ⟨(ht q hq).1, hrd ▸ (show q ≤ r from T.le_max' q hq), hf q hq⟩

/-- (22) with a primitive reference, without a lower bound on height. -/
theorem card_reduced (T : Finset ℤ) (hA : 0 < A)
    (ht : ∀ q ∈ T, 0 < q ∧ ∃ h : ℤ, IsCoprime h q ∧ W A α q h ≤ L) :
    (T.card : ℝ) ≤ 1 + 2 * L ^ 2 / A := by
  rcases T.eq_empty_or_nonempty with he | hn
  · rw [he, card_empty, Nat.cast_zero]; positivity
  choose! f hf using fun q hq => (ht q hq).2
  let r := T.max' hn
  have hr : r ∈ T := T.max'_mem hn
  have h := card_blocks (L := L) (α := α) T f hA (show (0 : ℤ) < 1 by norm_num)
    (ht r hr).1 (hf r hr).1.symm (by simpa using (hf r hr).2) (by
      intro q hq
      exact ⟨(ht q hq).1, by simpa using (show q ≤ r from T.le_max' q hq), (hf q hq).2⟩)
  simpa using h

/-- Strictly below the area threshold even the numerators agree. -/
theorem small_unique (hL : L ^ 2 < A) (hk : 0 < k) (hq : 0 < q)
    (hku : IsCoprime u k) (hqh : IsCoprime h q)
    (hu : W A α k u ≤ L) (hw : W A α q h ≤ L) : k = q ∧ u = h := by
  have hA := (sq_nonneg L).trans_lt hL
  have he : k * h - u * q = 0 := by
    apply int_zero hA
    apply lt_of_le_of_lt (det_bound hA α hk hq u h)
    apply lt_of_le_of_lt _ hL
    rw [sq]
    exact mul_le_mul hu hw (W_pos _ _ _ hq).le ((W_pos _ _ _ hq).le.trans hw)
  apply PathArithmetic.positive_primitive_unique hku.symm hqh.symm hk hq
  rw [mul_comm q, sub_eq_zero.mp he]

theorem card_small (T : Finset ℤ) (hL : L ^ 2 < A)
    (ht : ∀ q ∈ T, 0 < q ∧ ∃ h : ℤ, IsCoprime h q ∧ W A α q h ≤ L) : T.card ≤ 1 := by
  apply card_le_one.mpr
  intro k hk q hq
  obtain ⟨hk0, u, hku, hu⟩ := ht k hk
  obtain ⟨hq0, h, hqh, hw⟩ := ht q hq
  exact (small_unique hL hk0 hq0 hku hqh hu hw).1

theorem cubic_threshold (hS : 0 ≤ S) (hY : S ^ 5 ≤ Y) (hA : Y * S < A) :
    (S ^ 3) ^ 2 < A := by
  apply lt_of_le_of_lt _ hA
  convert mul_le_mul_of_nonneg_right hY hS using 1
  ring

#print axioms card_denominators
#print axioms card_reduced
#print axioms small_unique
#print axioms card_small

end Goldbach19.RichDen
