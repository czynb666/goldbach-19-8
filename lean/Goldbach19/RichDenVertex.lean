import Goldbach19.RichDen

/-! # Projected observations at one fixed denominator

Use real representatives of circle points. The projection errors are those
of the fine grid, so an observation pair is determined by its first index
and the first rounding integer modulo the opposite label.
-/

namespace Goldbach19.RichDen

open Finset

variable {Y A P G L α β θ φ ψ : ℝ} {p r : ℕ} {q h k u d n m : ℤ}

private theorem projected_error (hY : 0 < Y) (hA : Y * r ≤ A) (hq : 0 < q)
    (hp : |θ - r * α - n| ≤ 1 / (2 * 1024 * Y)) (h : ℤ) :
    Y * |q * θ - (((r : ℤ) * h + q * n : ℤ) : ℝ)| ≤
      q / 2 + |A * (q * α - h)| := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hA' := (mul_nonneg hY.le (Nat.cast_nonneg _)).trans hA
  have hp' : Y * |θ - r * α - n| ≤ 1 / 2 := by
    apply (mul_le_mul_of_nonneg_left hp hY.le).trans
    field_simp
    norm_num
  push_cast
  rw [show q * θ - (r * (h : ℝ) + q * (n : ℝ)) =
    q * (θ - r * α - n) + r * (q * α - h) by ring]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hY.le).trans
  rw [mul_add, abs_mul, abs_mul (r : ℝ), abs_mul A, abs_of_pos hq',
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r), abs_of_nonneg hA', mul_left_comm Y,
    ← mul_assoc Y (r : ℝ)]
  exact add_le_add ((mul_le_mul_of_nonneg_left hp' hq'.le).trans_eq (by ring))
    (mul_le_mul_of_nonneg_right hA (abs_nonneg _))

/-- Convert the lower bound for the first observation to the exact input of
`card_denominators`; no coprimality of `q` and the opposite label is needed. -/
theorem lifted_height (hY : 0 < Y) (hA : Y * r ≤ A)
    (hp : |θ - r * α - round (θ - r * α)| ≤ 1 / (2 * 1024 * Y))
    (height : ∀ q : ℤ, 0 < q → P / 2 ≤ q + Y * |q * θ - round (q * θ)|) :
    ∀ q h : ℤ, 0 < q → P / 3 ≤ W A α q h := by
  intro q h hq
  have hh := (mul_le_mul_of_nonneg_left (round_le _ _) hY.le).trans
    (projected_error hY hA hq hp h)
  unfold W
  linarith only [height q hq, hh, abs_nonneg (A * (q * α - h))]

private theorem second_close (hY : 0 < Y) (hpr : (p : ℝ) ≤ 2 * r)
    (h₁ : |θ - r * α - n| ≤ 1 / (2 * 1024 * Y))
    (h₂ : |θ - r * β - m| ≤ 1 / (2 * 1024 * Y))
    (h₃ : |φ - p * α - round (φ - p * α)| ≤ 1 / (2 * 1024 * Y))
    (h₄ : |ψ - p * β - round (ψ - p * β)| ≤ 1 / (2 * 1024 * Y))
    (hnm : (r : ℤ) ∣ n - m) : |φ - ψ - round (φ - ψ)| < 1 / Y := by
  obtain ⟨w, hw⟩ := hnm
  have hw' : (n : ℝ) - m = r * (w : ℝ) := by exact_mod_cast hw
  let e := 1 / (2 * 1024 * Y)
  have hdiff : (r : ℝ) * |α - β + w| ≤ e + e := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r), ← abs_mul]
    rw [show (r : ℝ) * (α - β + w) = (θ - r * β - m) - (θ - r * α - n) by
        linear_combination -hw']
    exact (abs_sub _ _).trans (add_le_add h₂ h₁)
  have hdiff' : (p : ℝ) * |α - β + w| ≤ 2 * (e + e) := by
    apply (mul_le_mul_of_nonneg_right hpr (abs_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hdiff (by norm_num)
  let a := round (φ - p * α)
  let b := round (ψ - p * β)
  refine (round_le _ (a - b - (p : ℤ) * w)).trans_lt ?_
  push_cast
  rw [show φ - ψ - (a - (b : ℝ) - p * (w : ℝ)) =
    ((φ - p * α - a) - (ψ - p * β - b)) + p * (α - β + w) by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul (p : ℝ), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)]
  apply lt_of_le_of_lt (add_le_add ((abs_sub _ _).trans (add_le_add h₃ h₄)) hdiff')
  unfold e
  field_simp
  norm_num

/-- Split a residue modulo `r = u*d` into its remainder modulo `u` and a
block number modulo `d`. The first component is forced by the folded image. -/
private theorem recover_residue {a b : ℤ} (hu : 0 < u) (hku : IsCoprime k u)
    (hr : (r : ℤ) = u * d) (hj : u * a + k * n = u * b + k * m)
    (he : n / u % d = m / u % d) : (r : ℤ) ∣ n - m := by
  have hdiv : u ∣ n - m := hku.symm.dvd_of_dvd_mul_left
    (show u ∣ k * (n - m) from ⟨b - a, by linear_combination hj⟩)
  obtain ⟨z, hz⟩ := hdiv
  have hd : d ∣ n / u - m / u :=
    Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he)
  rw [show n = m + u * z by omega, Int.add_mul_ediv_left _ _ hu.ne', add_sub_cancel_left] at hd
  rw [hr, hz]
  exact mul_dvd_mul_left u hd

private theorem folded_round (hY : 0 < Y) (hA : Y * r ≤ A) (hq : 0 < q)
    (hd : 0 < d) (hqk : q = k * d) (hru : (r : ℤ) = u * d) (hL : 2 * L < Y)
    (hp : |θ - r * α - n| ≤ 1 / (2 * 1024 * Y)) (hw : W A α q h ≤ L) :
    round (k * θ) = u * h + k * n ∧
      |k * θ - round (k * θ)| ≤ L / d / Y := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show (1 : ℤ) ≤ d by omega)
  have hd0 := zero_lt_one.trans_le hd'
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hsmall : L / d / Y < (1 : ℝ) / 2 := by
    have hL' := (W_pos _ _ _ hq).le.trans hw
    rw [div_lt_iff₀ hY]
    exact (div_le_self hL' hd').trans_lt (by linarith)
  have hb : |k * θ - ((u * h + k * n : ℤ) : ℝ)| ≤ L / d / Y := by
    rw [le_div_iff₀ hY, le_div_iff₀ hd0, mul_comm _ Y, mul_assoc, ← abs_of_pos hd0, ← abs_mul]
    have hh : Y * |q * θ - (((r : ℤ) * h + q * n : ℤ) : ℝ)| ≤ L := by
      unfold W at hw
      linarith only [projected_error hY hA hq hp h, hw, hq']
    apply le_trans _ hh
    apply le_of_eq
    rw [hqk, hru]
    push_cast
    ring_nf
  have he : round (k * θ) = u * h + k * n := by
    obtain ⟨ha, hb'⟩ := abs_lt.mp (hb.trans_lt hsmall)
    exact round_eq_iff.mpr ⟨by linarith, by linarith⟩
  exact ⟨he, (round_le _ _).trans hb⟩

open scoped Classical in
/-- The folded observation bound (12), with `G = Y / V₀²`. -/
def Folded (J : Finset ℕ) (θ : ℕ → ℝ) (Y G : ℝ) : Prop :=
  ∀ k : ℤ, 0 < k → (k : ℝ) ≤ Y → ∀ b : ℝ, 0 ≤ b →
    ((J.filter fun i => |k * θ i - round (k * θ i)| ≤ b).card : ℝ) ≤
      G * (k + Y * b) / 4

variable {J : Finset ℕ} {T : Finset (ℕ × ℕ)} {angle : ℕ → ℝ} {lift : ℕ × ℕ → ℝ}

/-- Fixed-denominator count. The fine grid saves a factor two over `G*L`:
the second coordinate is unique, even without retaining the cell or CRT data. -/
theorem card_vertices (hY : 0 < Y) (hG : 0 ≤ G) (hA : Y * r ≤ A)
    (hr : 0 < r) (hpr : (p : ℝ) ≤ 2 * r) (hL : 0 ≤ L) (hLY : 2 * L < Y)
    (hfold : Folded J angle Y G)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 1 / Y ≤ |angle i - angle j - round (angle i - angle j)|)
    (hsub : T ⊆ J ×ˢ J)
    (hl : ∀ x ∈ T, |angle x.1 - r * lift x - round (angle x.1 - r * lift x)| ≤
      1 / (2 * 1024 * Y))
    (ht : ∀ x ∈ T, |angle x.2 - p * lift x - round (angle x.2 - p * lift x)| ≤
      1 / (2 * 1024 * Y))
    (hq : 0 < q) (hw : ∀ x ∈ T, ∃ h : ℤ, W A (lift x) q h ≤ L) :
    (T.card : ℝ) ≤ G * L / 2 := by
  classical
  rcases T.eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · rw [he, card_empty, Nat.cast_zero]; positivity
  choose! f hf using hw
  obtain ⟨d, k, u, hd, hk, hku, hqk, hru⟩ := reduce hq (r : ℤ)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show (1 : ℤ) ≤ d by omega)
  have hd0 := zero_lt_one.trans_le hd'
  have hu : 0 < u := by
    apply (mul_lt_mul_iff_left₀ hd).mp
    rw [zero_mul, ← hru]; exact_mod_cast hr
  have hkL : (k : ℝ) ≤ L / d := by
    rw [le_div_iff₀ hd0, ← Int.cast_mul, ← hqk]
    exact (le_W ..).trans (hf x₀ hx₀)
  let b : ℝ := L / d / Y
  let I := J.filter fun i => |k * angle i - round (k * angle i)| ≤ b
  let box : Finset (ℕ × ℤ) := I ×ˢ Ico (0 : ℤ) d
  let n (x : ℕ × ℕ) := round (angle x.1 - r * lift x)
  let enc (x : ℕ × ℕ) := (x.1, n x / u % d)
  have hround (x) (hx : x ∈ T) := folded_round hY hA hq hd hqk hru hLY (hl x hx) (hf x hx)
  have hm : Set.MapsTo enc (T : Set (ℕ × ℕ)) (box : Set (ℕ × ℤ)) := by
    intro x hx
    change (x.1, n x / u % d) ∈ I ×ˢ Ico (0 : ℤ) d
    exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp (hsub hx)).1, (hround x hx).2⟩,
      mem_Ico.mpr ⟨Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩⟩
  have hi : Set.InjOn enc (T : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    have hxy := congrArg Prod.fst he
    change x.1 = y.1 at hxy
    have hj : u * f x + k * n x = u * f y + k * n y := by
      exact (hround x hx).1.symm.trans ((congrArg (fun i => round (k * angle i)) hxy).trans
        (hround y hy).1)
    have hn := recover_residue hu hku hru hj (congrArg Prod.snd he)
    refine Prod.ext hxy ?_
    by_contra hne
    have hsep' := hsep _ (mem_product.mp (hsub hx)).2 _ (mem_product.mp (hsub hy)).2 hne
    have hy' : |angle x.1 - r * lift y - n y| ≤ 1 / (2 * 1024 * Y) := by
      rw [hxy]; exact hl y hy
    exact hsep'.not_gt (second_close hY hpr (hl x hx) hy' (ht x hx) (ht y hy) hn)
  have hc : (T.card : ℤ) ≤ (I.card : ℤ) * d := by
    have hb := Nat.cast_le (α := ℤ) |>.mpr (card_le_card_of_injOn enc hm hi)
    rwa [show box = I ×ˢ Ico (0 : ℤ) d from rfl, card_product, Nat.cast_mul,
      Int.card_Ico_of_le _ _ hd.le, sub_zero] at hb
  have hkY := hkL.trans ((div_le_self hL hd').trans (show L ≤ Y by linarith))
  have hb : (I.card : ℝ) ≤ G * (k + Y * b) / 4 := hfold k hk hkY b (by unfold b; positivity)
  calc
    (T.card : ℝ) ≤ (I.card : ℝ) * d := by exact_mod_cast hc
    _ ≤ G * (k + Y * b) / 4 * d := mul_le_mul_of_nonneg_right hb hd0.le
    _ ≤ G * (L / d + Y * b) / 4 * d := by gcongr
    _ = G * L / 2 := by unfold b; field_simp; ring

#print axioms lifted_height
#print axioms card_vertices

end Goldbach19.RichDen
