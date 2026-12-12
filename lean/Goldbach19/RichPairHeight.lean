import Goldbach19.PathArithmetic

/-!
# Product counts in one rational row

The error parameter E bounds the path error after scaling by A, in units of
S^2. The coarse grid permits E = 48 and the fine grid E = 48 / 1024.
The sign of the determinant is the one used by `PathArithmetic`.
-/

namespace Goldbach19.RichPair

noncomputable def offset (A α : ℝ) (q h : ℤ) : ℝ := A * ((q : ℝ) * α - h)

noncomputable def W (A α : ℝ) (q h : ℤ) : ℝ := (q : ℝ) + |offset A α q h|

variable {S A α β E : ℝ} {q x y U V U' V' : ℤ}

theorem W_pos (hq : 0 < q) : 0 < W A α q x :=
  add_pos_of_pos_of_nonneg (by exact_mod_cast hq) (abs_nonneg _)

/-- Both equations use the same signed rounding integer. -/
structure Datum (S A α β E : ℝ) (q x y U V : ℤ) : Prop where
  loU : S ^ 2 ≤ (U : ℝ)
  hiU : (U : ℝ) < 4 * S ^ 2
  loV : S ^ 2 ≤ (V : ℝ)
  hiV : (V : ℝ) < 4 * S ^ 2
  prim : IsCoprime U V
  realizes : ∃ J : ℤ, U * x - V * y = q * J ∧
    |A * ((U : ℝ) * α - (V : ℝ) * β - J)| ≤ E * S ^ 2

theorem Datum.symm (h : Datum S A α β E q x y U V) : Datum S A β α E q y x V U := by
  obtain ⟨J, hj, he⟩ := h.realizes
  refine ⟨h.loV, h.hiV, h.loU, h.hiU, h.prim.symm, -J, by linear_combination -hj, ?_⟩
  rw [Int.cast_neg, show A * ((V : ℝ) * β - U * α - -↑J) =
    -(A * ((U : ℝ) * α - V * β - J)) by ring, abs_neg]
  exact he

theorem Datum.residual (h : Datum S A α β E q x y U V) (hq : 0 < q) :
    |(U : ℝ) * offset A α q x - V * offset A β q y| ≤ E * S ^ 2 * q := by
  obtain ⟨J, hj, he⟩ := h.realizes
  have hj' : (U : ℝ) * x - V * y = q * (J : ℝ) := by exact_mod_cast hj
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hid : (U : ℝ) * offset A α q x - V * offset A β q y =
      A * ((U : ℝ) * α - V * β - J) * q := by
    unfold offset
    linear_combination -A * hj'
  rw [hid, abs_mul, abs_of_pos hq']
  exact mul_le_mul_of_nonneg_right he hq'.le

theorem det_size (h : Datum S A α β E q x y U V)
    (h' : Datum S A α β E q x y U' V') :
    ((|U * V' - V * U'| : ℤ) : ℝ) ≤ 16 * S ^ 4 := by
  have hU := (sq_nonneg S).trans h.loU
  have hV := (sq_nonneg S).trans h.loV
  have hU' := (sq_nonneg S).trans h'.loU
  have hV' := (sq_nonneg S).trans h'.loV
  have h₁ := mul_le_mul h.hiU.le h'.hiV.le hV' (by positivity)
  have h₂ := mul_le_mul h.hiV.le h'.hiU.le hU' (by positivity)
  push_cast
  exact abs_le.mpr ⟨by linarith only [h₂, mul_nonneg hU hV'],
    by linarith only [h₁, mul_nonneg hV hU']⟩

/-- The two terms in the coefficient are respectively the denominator and
the displacement costs. Swapping both data gives the other endpoint. -/
theorem determinant_height (h : Datum S A α β E q x y U V)
    (h' : Datum S A α β E q x y U' V') (hq : 0 < q) :
    ((|U * V' - V * U'| : ℤ) : ℝ) * W A α q x ≤ (16 + 8 * E) * S ^ 4 * q := by
  let X := offset A α q x
  let Y := offset A β q y
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hV := (sq_nonneg S).trans h.loV
  have hV' := (sq_nonneg S).trans h'.loV
  have hres : ((|U * V' - V * U'| : ℤ) : ℝ) * |X| ≤ 8 * E * S ^ 4 * q := by
    push_cast
    rw [← abs_mul, show ((U : ℝ) * V' - V * U') * X =
        (V' : ℝ) * (U * X - V * Y) - V * (U' * X - V' * Y) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul (V : ℝ), abs_of_nonneg hV, abs_of_nonneg hV']
    refine (add_le_add (mul_le_mul h'.hiV.le (h.residual hq) (abs_nonneg _) (by positivity))
      (mul_le_mul h.hiV.le (h'.residual hq) (abs_nonneg _) (by positivity))).trans ?_
    exact le_of_eq (by ring)
  unfold W
  rw [mul_add]
  refine (add_le_add (mul_le_mul_of_nonneg_right (det_size h h') hq'.le) hres).trans ?_
  exact le_of_eq (by ring)

theorem coarse_height (h : Datum S A α β E q x y U V)
    (h' : Datum S A α β E q x y U' V') (hq : 0 < q) (hE : E ≤ 48) :
    ((|U * V' - V * U'| : ℤ) : ℝ) * W A α q x ≤ 400 * S ^ 4 * q := by
  refine (determinant_height h h' hq).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [hE] : 16 + 8 * E ≤ 400) (by positivity)) (by positivity)

private theorem floor_multiple {d D : ℤ} {R : ℝ} (hd : 0 < d) (hdiv : d ∣ D)
    (hb : ((|D| : ℤ) : ℝ) ≤ R * d) : |D| ≤ (⌊R⌋₊ : ℤ) * d := by
  obtain ⟨m, rfl⟩ := hdiv
  rw [abs_mul, abs_of_pos hd, mul_comm d, Int.cast_mul] at hb
  have hm : ((m.natAbs : ℕ) : ℝ) ≤ R := by
    have hh := le_of_mul_le_mul_right hb (show 0 < (d : ℝ) by exact_mod_cast hd)
    rw [← Int.cast_natCast, Int.natCast_natAbs]
    exact hh
  rw [abs_mul, abs_of_pos hd, mul_comm d]
  apply mul_le_mul_of_nonneg_right _ hd.le
  have hh : (m.natAbs : ℤ) ≤ (⌊R⌋₊ : ℤ) := by exact_mod_cast Nat.le_floor hm
  simpa only [Int.natCast_natAbs] using hh

/-- The integer strip width is the ceiling of the *real* lower bound.
Divisibility justifies rounding the determinant radius down. -/
theorem card_products_real {d : ℤ} {R : ℝ} (hS : 0 < S) (hU : S ^ 2 ≤ (U : ℝ))
    (hp : IsCoprime U V) (hd : 0 < d) (P : Finset (ℤ × ℤ))
    (hbox : ∀ w ∈ P, S ^ 2 ≤ (w.1 : ℝ) ∧ (w.1 : ℝ) < 4 * S ^ 2)
    (hdet : ∀ w ∈ P, d ∣ U * w.2 - V * w.1)
    (hsize : ∀ w ∈ P, ((|U * w.2 - V * w.1| : ℤ) : ℝ) ≤ R * d) :
    P.card ≤ 3 * (2 * ⌊R⌋₊ + 1) := by
  have hB : 0 < ⌈S ^ 2⌉ := Int.lt_ceil.mpr (by push_cast; positivity)
  refine PathArithmetic.card_products hB (Int.ceil_le.mpr hU) hp hd P ?_ hdet
    (fun w hw => floor_multiple hd (hdet w hw) (hsize w hw))
  intro w hw
  refine ⟨Int.ceil_le.mpr (hbox w hw).1, ?_⟩
  have hh := (hbox w hw).2.trans_le
    (mul_le_mul_of_nonneg_left (Int.le_ceil (S ^ 2)) (by norm_num : (0 : ℝ) ≤ 4))
  exact_mod_cast hh

theorem card_row_products (hS : 0 < S) (hq : 0 < q) (hx : IsCoprime x q) (hE : E ≤ 48)
    (P : Finset (ℤ × ℤ)) (hp : ∀ w ∈ P, Datum S A α β E q x y w.1 w.2) :
    P.card ≤ 3 * (2 * ⌊400 * S ^ 4 / W A α q x⌋₊ + 1) := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have h := hp a ha
  obtain ⟨J, hj, _⟩ := h.realizes
  refine card_products_real hS h.loU h.prim hq P (fun w hw => ⟨(hp w hw).loU, (hp w hw).hiU⟩)
    ?_ ?_
  · intro w hw
    obtain ⟨K, hk, _⟩ := (hp w hw).realizes
    exact PathArithmetic.row_determinant hx hj hk
  · intro w hw
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (W_pos hq)).mpr (coarse_height h (hp w hw) hq hE)

/-- With threshold S^3 the extra divisor gives at most 801 determinant
values, independently of the size of the original denominator. -/
theorem card_shared_products {p : ℤ} (hS : 0 < S) (hq : 0 < q)
    (hx : IsCoprime x q) (hy : IsCoprime y q) (hE : E ≤ 48)
    (hW : S ^ 3 ≤ W A α q x) (hl : S ≤ (p : ℝ))
    (h : Datum S A α β E q x y U V) (P : Finset (ℤ × ℤ))
    (hp : ∀ w ∈ P, Datum S A α β E q x y w.1 w.2)
    (hs : ∀ w ∈ P, (p ∣ U ∧ p ∣ w.1) ∨ (p ∣ V ∧ p ∣ w.2)) :
    P.card ≤ 3 * 801 := by
  have hp' : 0 < p := by exact_mod_cast hS.trans_le hl
  obtain ⟨J, hj, _⟩ := h.realizes
  have hr : ⌊(400 : ℝ)⌋₊ = 400 := by norm_num
  suffices P.card ≤ 3 * (2 * ⌊(400 : ℝ)⌋₊ + 1) by rw [hr] at this; exact this
  refine card_products_real hS h.loU h.prim (mul_pos hq hp') P
    (fun w hw => ⟨(hp w hw).loU, (hp w hw).hiU⟩) ?_ ?_
  · intro w hw
    obtain ⟨K, hk, _⟩ := (hp w hw).realizes
    exact PathArithmetic.shared_determinant h.prim hx hy hj hk (hs w hw)
  · intro w hw
    refine le_of_mul_le_mul_right ?_ (W_pos (A := A) (α := α) (x := x) hq)
    refine (coarse_height h (hp w hw) hq hE).trans ?_
    push_cast
    calc
      400 * S ^ 4 * (q : ℝ) = 400 * (q * S) * S ^ 3 := by ring
      _ ≤ 400 * (q * (p : ℝ)) * W A α q x := by gcongr

#print axioms determinant_height
#print axioms card_row_products
#print axioms card_shared_products

end Goldbach19.RichPair
