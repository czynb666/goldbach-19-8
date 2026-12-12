import Mathlib

/-!
# Integer arithmetic for two-edge paths in a rational row

The variables `x`, `z`, `y` denote integer numerators with common denominator `q`.
Write `s,t` and `l,f` for the two ordered label pairs, `j,k` for the signed
rounding integers, and `U = s*l`, `V = t*f`. Primitivity means `IsCoprime U V`.
Only the last counting lemma takes a size bound on the determinants as input.
-/

namespace PathArithmetic

variable {q x y z z' s t l f s' t' l' f' j k j' k' U V U' V' J J' : ℤ}

/-- Only cross-product inequalities are needed, even for the rotated paths. -/
theorem primitive_of_primes {a b c d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    IsCoprime ((a : ℤ) * b) ((c : ℤ) * d) := by
  have ac := ((Nat.coprime_primes ha hc).mpr hac).isCoprime
  have ad := ((Nat.coprime_primes ha hd).mpr had).isCoprime
  have bc := ((Nat.coprime_primes hb hc).mpr hbc).isCoprime
  have bd := ((Nat.coprime_primes hb hd).mpr hbd).isCoprime
  exact (ac.mul_right ad).mul_left (bc.mul_right bd)

/-- A common divisor of the first numerator and denominator of a primitive
plane divides the opposite product. This also applies in reverse. -/
theorem unreduced_dvd {d : ℤ}
    (hprim : ∃ a b c : ℤ, a * q + b * x + c * y = 1)
    (hdq : d ∣ q) (hdx : d ∣ x) (h : U * x - V * y = q * J) : d ∣ V := by
  obtain ⟨a, b, c, habc⟩ := hprim
  obtain ⟨m, hm⟩ := hdq
  obtain ⟨n, hn⟩ := hdx
  rw [hm, hn] at habc h
  have hdy : IsCoprime d y := by
    refine ⟨a * m + b * n, c, ?_⟩
    linear_combination habc
  apply hdy.dvd_of_dvd_mul_right
  refine ⟨U * n - m * J, ?_⟩
  linear_combination -h

private theorem unit_product (huv : IsCoprime U V) (hy : IsCoprime y q)
    (h : U * x - V * y = q * J) : IsCoprime U q := by
  obtain ⟨a, b, hab⟩ := huv
  obtain ⟨c, d, hcd⟩ := hy
  refine ⟨a + b * c * x, b * (d * V - c * J), ?_⟩
  linear_combination b * c * h + b * V * hcd + hab

/-- Reduced endpoints and primitive products force all the labels to be units. -/
theorem products_coprime (huv : IsCoprime U V) (hx : IsCoprime x q)
    (hy : IsCoprime y q) (h : U * x - V * y = q * J) :
    IsCoprime U q ∧ IsCoprime V q := by
  have hr : V * y - U * x = q * (-J) := by linear_combination -h
  exact ⟨unit_product huv hy h, unit_product huv.symm hx hr⟩

/-- Integral proportionality to a primitive vector, with the sign retained. -/
theorem primitive_line {A B : ℤ} (htl : IsCoprime t l) (h : l * A = t * B) :
    ∃! m : ℤ, A = t * m ∧ B = l * m := by
  obtain ⟨a, b, hab⟩ := htl
  refine ⟨a * A + b * B, ⟨?_, ?_⟩, ?_⟩
  · linear_combination b * h - A * hab
  · linear_combination -a * h - B * hab
  · rintro w ⟨hA, hB⟩
    linear_combination -a * hA - b * hB - w * hab

/-- A line through the origin contains at most one primitive point with
positive first coordinate. This also handles reduced fractions in one row. -/
theorem positive_primitive_unique (huv : IsCoprime U V) (huv' : IsCoprime U' V')
    (hu : 0 < U) (hu' : 0 < U') (h : U * V' = U' * V) : U = U' ∧ V = V' := by
  have hd : U ∣ U' := huv.dvd_of_dvd_mul_right ⟨V', h.symm⟩
  have hd' : U' ∣ U := huv'.dvd_of_dvd_mul_right ⟨V, h⟩
  have he := Int.dvd_antisymm hu.le hu'.le hd hd'
  rw [← he] at h
  exact ⟨he, mul_left_cancel₀ hu.ne' h.symm⟩

/-- The endpoint equation determines the unique reduced middle numerator.
Both signed edge equations hold exactly with the original denominator. -/
theorem exact_middle (hp : IsCoprime (s * l) (t * f)) (hx : IsCoprime x q)
    (hy : IsCoprime y q) (h : s * l * x - t * f * y = q * (l * j + t * k)) :
    ∃! z : ℤ, s * x - t * z = q * j ∧ l * z - f * y = q * k ∧ IsCoprime z q := by
  have hs := (products_coprime hp hx hy h).1.of_mul_left_left
  have htl := hp.of_mul_left_right.of_mul_right_left.symm
  have he : l * (s * x - q * j) = t * (f * y + q * k) := by linear_combination h
  obtain ⟨w, ⟨hw, hw'⟩, huniq⟩ := primitive_line htl he
  have htw : IsCoprime (t * w) q := by
    rw [← hw]
    exact IsCoprime.sub_mul_left_left_iff.mpr (hs.mul_left hx)
  refine ⟨w, ⟨?_, ?_, htw.of_mul_left_right⟩, ?_⟩
  · linear_combination hw
  · linear_combination -hw'
  · rintro v ⟨h₁, h₂, _⟩
    exact huniq v ⟨by linear_combination h₁, by linear_combination -h₂⟩

/-- Every path in the enlarged row satisfies the same composition formula. -/
theorem compose (h₁ : s * x - t * z = q * j) (h₂ : l * z - f * y = q * k) :
    s * l * x - t * f * y = q * (l * j + t * k) := by
  linear_combination l * h₁ + t * h₂

/-- For one fixed edge the two row vectors have determinant divisible by t. -/
theorem edge_index {q' x' : ℤ} (hst : IsCoprime s t)
    (h : s * x - t * z = q * j) (h' : s * x' - t * z' = q' * j) :
    t ∣ q * x' - q' * x := by
  apply hst.symm.dvd_of_dvd_mul_left
  refine ⟨q * z' - q' * z, ?_⟩
  linear_combination q * h' - q' * h

/-- Every residue class of s*x - q*j modulo t occurs, so the restriction on
row vectors has full index t for positive t. -/
theorem edge_residues (hst : IsCoprime s t) (q j r : ℤ) :
    ∃ x z : ℤ, s * x - q * j = r + t * z := by
  obtain ⟨a, b, hab⟩ := hst
  refine ⟨a * (r + q * j), -b * (r + q * j), ?_⟩
  linear_combination (r + q * j) * hab

/-- Divisibility of the determinant at fixed endpoints. -/
theorem row_determinant (hx : IsCoprime x q)
    (h : U * x - V * y = q * J) (h' : U' * x - V' * y = q * J') :
    q ∣ U * V' - V * U' := by
  apply hx.symm.dvd_of_dvd_mul_right
  refine ⟨V' * J - V * J', ?_⟩
  linear_combination V' * h - V * h'

/-- Sharing a factor on the same product side gives the extra divisor p. -/
theorem shared_determinant {p : ℤ} (huv : IsCoprime U V) (hx : IsCoprime x q)
    (hy : IsCoprime y q) (h : U * x - V * y = q * J) (h' : U' * x - V' * y = q * J')
    (hp : (p ∣ U ∧ p ∣ U') ∨ (p ∣ V ∧ p ∣ V')) :
    q * p ∣ U * V' - V * U' := by
  obtain ⟨hu, hv⟩ := products_coprime huv hx hy h
  have hd := row_determinant hx h h'
  rcases hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact (hu.of_isCoprime_of_dvd_left h₁).symm.mul_dvd hd
      (dvd_sub (h₁.mul_right V') (h₂.mul_left V))
  · exact (hv.of_isCoprime_of_dvd_left h₁).symm.mul_dvd hd
      (dvd_sub (h₂.mul_left U) (h₁.mul_right U'))

/-- Rotation via the original endpoints allows coincidences on opposite sides. -/
theorem rotated_primitive
    (hp : IsCoprime (s * l) (t * f)) (hp' : IsCoprime (s' * l') (t' * f'))
    (hU : IsCoprime (s * l) (s' * l')) (hV : IsCoprime (t * f) (t' * f')) :
    IsCoprime (t * s') (s * t') ∧ IsCoprime (l * f') (f * l') := by
  have hst := hp.of_mul_left_left.of_mul_right_left
  have hlf := hp.of_mul_left_right.of_mul_right_right
  have hst' := hp'.of_mul_left_left.of_mul_right_left
  have hlf' := hp'.of_mul_left_right.of_mul_right_right
  have hss := hU.of_mul_left_left.of_mul_right_left
  have htt := hV.of_mul_left_left.of_mul_right_left
  have hll := hU.of_mul_left_right.of_mul_right_right
  have hff := hV.of_mul_left_right.of_mul_right_right
  exact ⟨(hst.symm.mul_right htt).mul_left (hss.symm.mul_right hst'),
    (hlf.mul_right hll).mul_left (hff.symm.mul_right hlf'.symm)⟩

/-- Rotation also preserves both exact endpoint relations for z and z'. -/
theorem rotated_exact (h₁ : s * x - t * z = q * j) (h₂ : l * z - f * y = q * k)
    (h₁' : s' * x - t' * z' = q * j') (h₂' : l' * z' - f' * y = q * k') :
    t * s' * z - s * t' * z' = q * (s * j' - s' * j) ∧
    l * f' * z - f * l' * z' = q * (f' * k - f * k') := by
  constructor
  · linear_combination s * h₁' - s' * h₁
  · linear_combination f' * h₂ - f * h₂'

/-- The integer points in each determinant fiber differ by multiples of (U,V). -/
theorem determinant_fiber {a b c d : ℤ} (hp : IsCoprime U V)
    (he : U * b - V * a = U * d - V * c) :
    ∃! m : ℤ, a - c = U * m ∧ b - d = V * m := by
  apply primitive_line hp
  linear_combination -he

private theorem narrow_strip {a c B : ℤ} (hB : 0 < B) (hU : B ≤ U)
    (he : a / B = c / B) (hd : U ∣ a - c) : a = c := by
  have ha := (Int.le_ediv_iff_mul_le hB).mp (le_refl (a / B))
  have hc := (Int.le_ediv_iff_mul_le hB).mp he.le
  have ha' := (Int.ediv_lt_iff_lt_mul hB).mp (show a / B < a / B + 1 by omega)
  have hc' := (Int.ediv_lt_iff_lt_mul hB).mp (show c / B < a / B + 1 by omega)
  rw [add_mul, one_mul] at ha' hc'
  have : a - c = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

/-- A finite dyadic bound for distinct product pairs. Take B equal to the
square of the label scale, and d equal to q or q times the common prime.
The height estimate for the determinant and the path multiplicity are separate. -/
theorem card_products {B d : ℤ} {N : ℕ} (hB : 0 < B) (hU : B ≤ U)
    (hp : IsCoprime U V) (hd : 0 < d) (S : Finset (ℤ × ℤ))
    (hbox : ∀ w ∈ S, B ≤ w.1 ∧ w.1 < 4 * B)
    (hdet : ∀ w ∈ S, d ∣ U * w.2 - V * w.1)
    (hsize : ∀ w ∈ S, |U * w.2 - V * w.1| ≤ (N : ℤ) * d) :
    S.card ≤ 3 * (2 * N + 1) := by
  let F : ℤ × ℤ → ℤ × ℤ := fun w => (w.1 / B, (U * w.2 - V * w.1) / d)
  let T := Finset.Ico (1 : ℤ) 4 ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hmaps : Set.MapsTo F (S : Set (ℤ × ℤ)) (T : Set (ℤ × ℤ)) := by
    intro w hw
    obtain ⟨hlo, hhi⟩ := hbox w hw
    obtain ⟨hneg, hpos⟩ := abs_le.mp (hsize w hw)
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · exact (Int.le_ediv_iff_mul_le hB).mpr (by simpa only [one_mul] using hlo)
    · exact (Int.ediv_lt_iff_lt_mul hB).mpr hhi
    · apply (Int.mul_le_mul_iff_of_pos_right hd).mp
      change -(N : ℤ) * d ≤ (U * w.2 - V * w.1) / d * d
      rw [neg_mul, Int.ediv_mul_cancel (hdet w hw)]
      exact hneg
    · apply (Int.mul_le_mul_iff_of_pos_right hd).mp
      change (U * w.2 - V * w.1) / d * d ≤ (N : ℤ) * d
      rw [Int.ediv_mul_cancel (hdet w hw)]
      exact hpos
  have hinj : Set.InjOn F (S : Set (ℤ × ℤ)) := by
    intro w hw v hv he
    have hdiv : w.1 / B = v.1 / B := congrArg Prod.fst he
    have heq : U * w.2 - V * w.1 = U * v.2 - V * v.1 := by
      have hh := congrArg (fun p : ℤ × ℤ => p.2 * d) he
      change (U * w.2 - V * w.1) / d * d = (U * v.2 - V * v.1) / d * d at hh
      rwa [Int.ediv_mul_cancel (hdet w hw), Int.ediv_mul_cancel (hdet v hv)] at hh
    obtain ⟨m, ⟨hm, _⟩, _⟩ := determinant_fiber hp heq
    have hfst := narrow_strip hB hU hdiv ⟨m, hm⟩
    rw [hfst] at heq
    apply Prod.ext hfst
    apply mul_left_cancel₀ (lt_of_lt_of_le hB hU).ne'
    linear_combination heq
  refine (Finset.card_le_card_of_injOn F hmaps hinj).trans ?_
  dsimp only [T]
  rw [Finset.card_product, Int.card_Ico, Int.card_Icc]
  apply Nat.mul_le_mul_left 3
  omega

#print axioms primitive_of_primes
#print axioms unreduced_dvd
#print axioms products_coprime
#print axioms primitive_line
#print axioms positive_primitive_unique
#print axioms exact_middle
#print axioms compose
#print axioms edge_index
#print axioms edge_residues
#print axioms row_determinant
#print axioms shared_determinant
#print axioms rotated_primitive
#print axioms rotated_exact
#print axioms determinant_fiber
#print axioms card_products

end PathArithmetic
