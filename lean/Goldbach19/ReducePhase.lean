import Conjectures.Goldbach.GrhGoldbachExceptionDensity

/-!
# Principal coefficients on a full grid of rational phases

Reducing a grid point changes its modulus. The corresponding phase on units
is pulled back from the reduced modulus, so its average is unchanged.
-/

namespace Goldbach19.Additive

open GoldbachDensity GoldbachDensityCircle ArithmeticFunction

/-- Evaluate the sum of `f (v * π u)` in both orders. Translation in the
smaller group lifts along the surjection `π` to translation in the larger one. -/
private theorem principal_pullback {h q : ℕ} [NeZero h] [NeZero q] (hd : q ∣ h)
    (f : (ZMod q)ˣ → ℂ) :
    charCoefficient (fun u => f (ZMod.unitsMap hd u)) 1 = charCoefficient f 1 := by
  let π := ZMod.unitsMap hd
  have hleft (v : (ZMod q)ˣ) : ∑ u, f (v * π u) = ∑ u, f (π u) := by
    obtain ⟨w, rfl⟩ := (show Function.Surjective π from ZMod.unitsMap_surjective hd) v
    simp_rw [← map_mul]
    exact (Group.mulLeft_bijective w).sum_comp (fun u => f (π u))
  have hright (u : (ZMod h)ˣ) : ∑ v, f (v * π u) = ∑ v, f v :=
    (Group.mulRight_bijective (π u)).sum_comp f
  have ht (n : ℕ) [NeZero n] : (n.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  simp [charCoefficient]
  apply (div_eq_div_iff (ht h) (ht q)).mpr
  calc
    _ = ∑ v, ∑ u, f (v * π u) := by
      simp only [hleft, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
        nsmul_eq_mul]
      exact mul_comm _ _
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [hright, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
        nsmul_eq_mul]
      exact mul_comm _ _

/-- Use the same natural representative in both additive phases. -/
private theorem phase_pullback {h b q a : ℕ} [NeZero h] [NeZero q] (hd : q ∣ h)
    (he : (b : ℝ) / h = (a : ℝ) / q) (u : (ZMod h)ˣ) :
    rationalAdditivePhase h b u = rationalAdditivePhase q a (ZMod.unitsMap hd u) := by
  have hcast : (b : ℂ) / h = (a : ℂ) / q := by
    simpa using congrArg Complex.ofReal he
  have hu := rationalAdditivePhase_nat h b (u : ZMod h).val
  rw [ZMod.natCast_zmod_val] at hu
  rw [hu, ZMod.unitsMap_val, ← ZMod.natCast_val, rationalAdditivePhase_nat]
  congr 1
  rw [mul_right_comm _ (b : ℂ), mul_right_comm _ (a : ℂ), mul_div_assoc,
    mul_div_assoc _ _ (q : ℂ), hcast]

/-- Every numerator on the grid has the principal coefficient at its reduced
denominator, including the point `0/h`, whose reduced fraction is `0/1`. -/
theorem reduce_phase (h b : ℕ) [NeZero h] (hb : b < h) :
    ∃ q a : ℕ, 0 < q ∧ q ≤ h ∧ a < q ∧ a.Coprime q ∧
      (b:ℝ) / (h:ℝ) = (a:ℝ) / (q:ℝ) ∧
      charCoefficient (fun u : (ZMod h)ˣ => rationalAdditivePhase h b u) 1 =
        ((moebius q : ℤ) : ℂ) / (q.totient : ℂ) := by
  obtain ⟨g, a, q, hg, hcop, hb', hh'⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_right b (NeZero.pos h))
  have haq : a < q := Nat.lt_of_mul_lt_mul_right (a := g) (by rwa [← hb', ← hh'])
  have hq : 0 < q := Nat.zero_lt_of_lt haq
  let : NeZero q := ⟨hq.ne'⟩
  have hd : q ∣ h := ⟨g, hh'⟩
  have he : (b : ℝ) / h = (a : ℝ) / q := by
    rw [hb', hh', Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (by positivity)]
  refine ⟨q, a, hq, Nat.le_of_dvd (NeZero.pos h) hd, haq, hcop, he, ?_⟩
  simp_rw [phase_pullback hd he]
  exact (principal_pullback hd (fun u => rationalAdditivePhase q a u)).trans
    (rationalAdditive_principal q a hcop)


end Goldbach19.Additive
