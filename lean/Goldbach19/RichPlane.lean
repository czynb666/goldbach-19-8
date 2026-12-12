import Goldbach19.RichPairHeight

/-!
# A common primitive plane for the paths at two rich endpoints

Fine cells make the integer three-row determinant strictly smaller than one.
The primitive plane makes every two-row determinant a multiple of its denominator,
even before either endpoint numerator has been reduced individually.
-/

namespace Goldbach19.RichPlane

open Finset

variable {ι : Type*} {P : Finset ι} {U V J : ι → ℤ} {S B A α β : ℝ}

def Primitive (q x y : ℤ) : Prop := ∃ a b c : ℤ, a * q + b * x + c * y = 1

private lemma reduce_pos {Q X Y : ℤ} (hQ : 0 < Q) :
    ∃ q x y d : ℤ, 0 < q ∧ d ≠ 0 ∧ Primitive q x y ∧
      Q = d * q ∧ X = d * x ∧ Y = d * y := by
  let g : ℤ := Int.gcd Q X
  let d : ℤ := Int.gcd g Y
  have hg : 0 < g := by unfold g; exact_mod_cast Int.gcd_pos_of_ne_zero_left X hQ.ne'
  have hd : 0 < d := by unfold d; exact_mod_cast Int.gcd_pos_of_ne_zero_left Y hg.ne'
  have hdg : d ∣ g := Int.gcd_dvd_left g Y
  obtain ⟨q, hq⟩ := hdg.trans (Int.gcd_dvd_left Q X)
  obtain ⟨x, hx⟩ := hdg.trans (Int.gcd_dvd_right Q X)
  obtain ⟨y, hy⟩ := Int.gcd_dvd_right g Y
  have hy' : Y = d * y := hy
  refine ⟨q, x, y, d, pos_of_mul_pos_right (hq ▸ hQ : 0 < d * q) hd.le,
    hd.ne', ?_, hq, hx, hy'⟩
  have h₁ : g = Q * Int.gcdA Q X + X * Int.gcdB Q X := Int.gcd_eq_gcd_ab Q X
  have h₂ : d = g * Int.gcdA g Y + Y * Int.gcdB g Y := Int.gcd_eq_gcd_ab g Y
  refine ⟨Int.gcdA Q X * Int.gcdA g Y, Int.gcdB Q X * Int.gcdA g Y, Int.gcdB g Y, ?_⟩
  apply mul_left_cancel₀ hd.ne'
  linear_combination -h₂ - Int.gcdA g Y * h₁ - Int.gcdA Q X * Int.gcdA g Y * hq -
    Int.gcdB Q X * Int.gcdA g Y * hx - Int.gcdB g Y * hy'

lemma primitive_plane_of_eq {Q X Y : ℤ} (hQ : Q ≠ 0)
    (he : ∀ i ∈ P, U i * X - V i * Y = Q * J i) :
    ∃ q x y : ℤ, 0 < q ∧ Primitive q x y ∧ ∀ i ∈ P, U i * x - V i * y = q * J i := by
  have aux : ∀ D H K : ℤ, 0 < D → (∀ i ∈ P, U i * H - V i * K = D * J i) →
      ∃ q x y : ℤ, 0 < q ∧ Primitive q x y ∧ ∀ i ∈ P, U i * x - V i * y = q * J i := by
    intro D H K hD h
    obtain ⟨q, x, y, d, hq, hd, hp, rfl, rfl, rfl⟩ := reduce_pos (X := H) (Y := K) hD
    refine ⟨q, x, y, hq, hp, fun i hi => ?_⟩
    apply mul_left_cancel₀ hd
    linear_combination h i hi
  rcases lt_or_gt_of_ne hQ with h | h
  · refine aux (-Q) (-X) (-Y) (neg_pos.mpr h) (fun i hi => ?_)
    linear_combination -(he i hi)
  · exact aux Q X Y h he

/-- Both numerators enter the Bezout identity, so neither must be a unit modulo q. -/
lemma Primitive.dvd_det {q x y u v j u' v' j' : ℤ} (hp : Primitive q x y)
    (h : u * x - v * y = q * j) (h' : u' * x - v' * y = q * j') :
    q ∣ u * v' - v * u' := by
  obtain ⟨a, b, c, hc⟩ := hp
  refine ⟨a * (u * v' - v * u') + b * (v' * j - v * j') + c * (u' * j - u * j'), ?_⟩
  linear_combination (b * v' + c * u') * h - (b * v + c * u) * h' - (u * v' - v * u') * hc

structure Box (S : ℝ) (u v : ℤ) : Prop where
  upos : 0 < u
  vpos : 0 < v
  ule : (u : ℝ) ≤ 4 * S ^ 2
  vle : (v : ℝ) ≤ 4 * S ^ 2

lemma Box.det_le {u v u' v' : ℤ} (h : Box S u v) (h' : Box S u' v') :
    |(u : ℝ) * v' - v * u'| ≤ 16 * S ^ 4 := by
  have hu : (0 : ℝ) < u := by exact_mod_cast h.upos
  have hv : (0 : ℝ) < v := by exact_mod_cast h.vpos
  have hu' : (0 : ℝ) < u' := by exact_mod_cast h'.upos
  have hv' : (0 : ℝ) < v' := by exact_mod_cast h'.vpos
  have hm : 4 * S ^ 2 * (4 * S ^ 2) = 16 * S ^ 4 := by ring
  have l := (mul_le_mul h.vle h'.ule hu'.le (by positivity)).trans_eq hm
  have r := (mul_le_mul h.ule h'.vle hv'.le (by positivity)).trans_eq hm
  exact abs_le.mpr ⟨by linarith [mul_pos hu hv'], by linarith [mul_pos hv hu']⟩

/-- Expansion in the column of real errors proves the integer plane equation. -/
lemma fine_plane_eq (hB : 0 < B) (hS : S ^ 4 ≤ B)
    (hb : ∀ i ∈ P, Box S (U i) (V i))
    (he : ∀ i ∈ P, |(U i : ℝ) * α - V i * β - J i| ≤ 12 / (1024 * B))
    {a b c : ι} (ha : a ∈ P) (hb' : b ∈ P) (hc : c ∈ P) :
    U c * (J a * V b - V a * J b) - V c * (J a * U b - U a * J b) =
      (U a * V b - V a * U b) * J c := by
  let d := fun i k => (U i : ℝ) * V k - V i * U k
  let e := fun i => (U i : ℝ) * α - V i * β - J i
  have term : ∀ i ∈ P, ∀ j ∈ P, ∀ k ∈ P, |d i j * e k| ≤ 3 / 16 := by
    intro i hi j hj k hk
    have hd : |d i j| ≤ 16 * B := ((hb i hi).det_le (hb j hj)).trans
      (mul_le_mul_of_nonneg_left hS (by norm_num))
    rw [abs_mul]
    refine (mul_le_mul hd (he k hk) (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
    ring
  let D := U c * (J a * V b - V a * J b) - V c * (J a * U b - U a * J b) -
    (U a * V b - V a * U b) * J c
  have expand : (D : ℝ) = d b c * e a + d c a * e b + d a b * e c := by
    dsimp [D, d, e]
    push_cast
    ring
  have hD : |(D : ℝ)| < 1 := by
    rw [expand]
    refine (abs_add_le _ _).trans_lt ?_
    linarith [abs_add_le (d b c * e a) (d c a * e b), term b hb' c hc a ha,
      term c hc a ha b hb', term a ha b hb' c hc]
  have hZ : |D| < 1 := by exact_mod_cast hD
  have : D = 0 := by have := abs_lt.mp hZ; omega
  exact sub_eq_zero.mp this

theorem fine_plane (hB : 0 < B) (hS : S ^ 4 ≤ B)
    (hb : ∀ i ∈ P, Box S (U i) (V i)) (hp : ∀ i ∈ P, IsCoprime (U i) (V i))
    (he : ∀ i ∈ P, |(U i : ℝ) * α - V i * β - J i| ≤ 12 / (1024 * B))
    (hk : 1 < (P.image fun i => (U i, V i)).card) :
    ∃ q x y : ℤ, 0 < q ∧ Primitive q x y ∧ ∀ i ∈ P, U i * x - V i * y = q * J i := by
  obtain ⟨w, hw, w', hw', hne⟩ := Finset.one_lt_card.mp hk
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
  obtain ⟨b, hc, rfl⟩ := mem_image.mp hw'
  have hd : U a * V b - V a * U b ≠ 0 := by
    intro h
    obtain ⟨h₁, h₂⟩ := PathArithmetic.positive_primitive_unique (hp a ha) (hp b hc)
      (hb a ha).upos (hb b hc).upos (by linear_combination h)
    exact hne (Prod.ext h₁ h₂)
  exact primitive_plane_of_eq hd (fun _ hi => fine_plane_eq hB hS hb he ha hc hi)

/-- Taking the reference product with maximum first coordinate avoids the
three strips needed for an arbitrary reference in `PathArithmetic.card_products`. -/
theorem card_products {q x y : ℤ} {R : ℝ} (hq : 0 < q) (hp : Primitive q x y)
    (hR : 0 ≤ R) (T : Finset (ℤ × ℤ))
    (ht : ∀ w ∈ T, 0 < w.1 ∧ IsCoprime w.1 w.2 ∧ ∃ j : ℤ, w.1 * x - w.2 * y = q * j)
    (hs : ∀ a ∈ T, ∀ w ∈ T, ((|a.1 * w.2 - a.2 * w.1| : ℤ) : ℝ) ≤ R * q) :
    (T.card : ℝ) ≤ 1 + 2 * R := by
  rcases T.eq_empty_or_nonempty with rfl | hn
  · rw [card_empty, Nat.cast_zero]; positivity
  obtain ⟨a, ha, hmax⟩ := T.exists_max_image Prod.fst hn
  obtain ⟨ha₀, hpa, j, hj⟩ := ht a ha
  let f (w : ℤ × ℤ) := (a.1 * w.2 - a.2 * w.1) / q
  have hf : ∀ w ∈ T, f w * q = a.1 * w.2 - a.2 * w.1 := by
    intro w hw
    obtain ⟨k, hk⟩ := (ht w hw).2.2
    exact Int.ediv_mul_cancel (hp.dvd_det hj hk)
  have hm : Set.MapsTo f (T : Set (ℤ × ℤ)) (Icc (-⌊R⌋) ⌊R⌋ : Finset ℤ) := by
    intro w hw
    apply mem_Icc.mpr
    apply abs_le.mp
    apply Int.le_floor.mpr
    have h := hs a ha w hw
    rw [← hf w hw, abs_mul, abs_of_pos hq, Int.cast_mul] at h
    exact le_of_mul_le_mul_right h (by exact_mod_cast hq)
  have hi : Set.InjOn f (T : Set (ℤ × ℤ)) := by
    intro u hu v hv he
    have hdet := (hf u hu).symm.trans ((congrArg (· * q) he).trans (hf v hv))
    obtain ⟨m, ⟨hm, _⟩, _⟩ := PathArithmetic.determinant_fiber hpa hdet
    have h₁ := (ht u hu).1
    have h₂ := (ht v hv).1
    have h₃ := hmax u hu
    have h₄ := hmax v hv
    have hu' : u.1 - v.1 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (show a.1 ∣ u.1 - v.1 from ⟨m, hm⟩) (by omega)
    have hv' := sub_eq_zero.mp hu'
    rw [hv'] at hdet
    exact Prod.ext hv' (mul_left_cancel₀ ha₀.ne' (sub_left_inj.mp hdet))
  have hfloor := Int.floor_nonneg.mpr hR
  have hcard : (T.card : ℤ) ≤ 1 + 2 * ⌊R⌋ := by
    calc
      _ ≤ ((Icc (-⌊R⌋) ⌊R⌋).card : ℤ) := Nat.cast_le.mpr (card_le_card_of_injOn f hm hi)
      _ = _ := by rw [Int.card_Icc_of_le _ _ (by omega)]; ring
  calc
    (T.card : ℝ) ≤ 1 + 2 * (⌊R⌋ : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := by gcongr; exact Int.floor_le R

open RichPair

variable {q x y : ℤ}

lemma fine_error {e : ℝ} (hA : 0 ≤ A) (hA' : A ≤ 4 * B * S ^ 2)
    (hB : 0 < B) (he : |e| ≤ 12 / (1024 * B)) :
    |A * e| ≤ 48 / 1024 * S ^ 2 := by
  rw [abs_mul, abs_of_nonneg hA]
  refine (mul_le_mul hA' he (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring

/-- The fine-grid constants even allow comparison by four. -/
theorem compare {u v : ℤ} (hS : 0 < S) (hq : 0 < q)
    (h : Datum S A α β (48 / 1024) q x y u v) : W A α q x ≤ 4 * W A β q y := by
  have hu := (sq_nonneg S).trans h.loU
  have hv := (sq_nonneg S).trans h.loV
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  let X := offset A α q x
  let Y := offset A β q y
  have hX : S ^ 2 * |X| ≤ 48 / 1024 * S ^ 2 * q + 4 * S ^ 2 * |Y| := by
    calc
      _ ≤ (u : ℝ) * |X| := mul_le_mul_of_nonneg_right h.loU (abs_nonneg _)
      _ = |(u : ℝ) * X - v * Y + v * Y| := by rw [sub_add_cancel, abs_mul, abs_of_nonneg hu]
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul (v : ℝ), abs_of_nonneg hv]
        exact add_le_add (h.residual hq) (mul_le_mul_of_nonneg_right h.hiV.le (abs_nonneg _))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hS)
  change S ^ 2 * (q + |X|) ≤ S ^ 2 * (4 * (q + |Y|))
  linarith only [hX, mul_pos (sq_pos_of_pos hS) hq']

private lemma of_det_bound {w : ℝ} {T : Finset (ℤ × ℤ)}
    (hq : 0 < q) (hp : Primitive q x y) (hw : 0 < w)
    (ht : ∀ a ∈ T, 0 < a.1 ∧ IsCoprime a.1 a.2 ∧ ∃ j : ℤ, a.1 * x - a.2 * y = q * j)
    (hs : ∀ a ∈ T, ∀ b ∈ T, ((|a.1 * b.2 - a.2 * b.1| : ℤ) : ℝ) * w ≤
      (16 + 8 * (48 / 1024)) * S ^ 4 * q)
    (hm : 8 ≤ P.card) (hmul : P.card ≤ 4 * T.card) : (P.card : ℝ) * w ≤ 512 * S ^ 4 := by
  have hb : (T.card : ℝ) ≤ 1 + 2 * ((16 + 8 * (48 / 1024)) * S ^ 4 / w) := by
    refine card_products hq hp (by positivity) T ht ?_
    intro a ha b hb
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hw).mpr (hs a ha b hb)
  have h₁ : (8 : ℝ) ≤ P.card := by exact_mod_cast hm
  have h₂ : (P.card : ℝ) ≤ 4 * T.card := by exact_mod_cast hmul
  have h₃ := mul_le_mul_of_nonneg_right hb hw.le
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hw.ne'] at h₃
  linarith only [h₃, mul_le_mul_of_nonneg_right h₁ hw.le,
    mul_le_mul_of_nonneg_right h₂ hw.le, show 0 ≤ S ^ 4 by positivity]

/-- A single primitive plane and both endpoint budgets for an entire rich
pair. All input errors may be nonzero and need not be distinct. -/
theorem rich_plane (hS : 0 < S) (hB : 0 < B) (hSB : S ^ 4 ≤ B)
    (hA : 0 ≤ A) (hA' : A ≤ 4 * B * S ^ 2)
    (hu : ∀ i ∈ P, S ^ 2 ≤ (U i : ℝ) ∧ (U i : ℝ) < 4 * S ^ 2)
    (hv : ∀ i ∈ P, S ^ 2 ≤ (V i : ℝ) ∧ (V i : ℝ) < 4 * S ^ 2)
    (hp : ∀ i ∈ P, IsCoprime (U i) (V i))
    (he : ∀ i ∈ P, |(U i : ℝ) * α - V i * β - J i| ≤ 12 / (1024 * B))
    (hm : 8 ≤ P.card) (hmul : P.card ≤ 4 * (P.image fun i => (U i, V i)).card) :
    ∃ q x y : ℤ, 0 < q ∧ Primitive q x y ∧ (∀ i ∈ P, U i * x - V i * y = q * J i) ∧
      (P.card : ℝ) * W A α q x ≤ 512 * S ^ 4 ∧ (P.card : ℝ) * W A β q y ≤ 512 * S ^ 4 ∧
      W A α q x ≤ 4 * W A β q y ∧ W A β q y ≤ 4 * W A α q x := by
  let T := P.image fun i => (U i, V i)
  have hbox : ∀ i ∈ P, Box S (U i) (V i) := by
    intro i hi
    refine ⟨?_, ?_, (hu i hi).2.le, (hv i hi).2.le⟩
    · exact_mod_cast (sq_pos_of_pos hS).trans_le (hu i hi).1
    · exact_mod_cast (sq_pos_of_pos hS).trans_le (hv i hi).1
  obtain ⟨q, x, y, hq, hprim, hplane⟩ := fine_plane hB hSB hbox hp he (by omega)
  have ht : ∀ w ∈ T, Datum S A α β (48 / 1024) q x y w.1 w.2 := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    exact ⟨(hu i hi).1, (hu i hi).2, (hv i hi).1, (hv i hi).2, hp i hi,
      J i, hplane i hi, fine_error hA hA' hB (he i hi)⟩
  have ht' : ∀ w ∈ T, 0 < w.1 ∧ IsCoprime w.1 w.2 ∧ ∃ j : ℤ, w.1 * x - w.2 * y = q * j := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    exact ⟨(hbox i hi).upos, hp i hi, J i, hplane i hi⟩
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < T.card by unfold T; omega)
  refine ⟨q, x, y, hq, hprim, hplane, ?_, ?_, compare hS hq (ht a ha),
    compare hS hq (ht a ha).symm⟩
  · exact of_det_bound hq hprim (W_pos hq) ht' (fun a ha b hb =>
      determinant_height (ht a ha) (ht b hb) hq) hm hmul
  · refine of_det_bound hq hprim (W_pos hq) ht' ?_ hm hmul
    intro a ha b hb
    rw [← abs_sub_comm]
    exact determinant_height (ht a ha).symm (ht b hb).symm hq

#print axioms fine_plane
#print axioms card_products
#print axioms rich_plane

end Goldbach19.RichPlane
