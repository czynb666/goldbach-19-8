import Goldbach19.ArcCoefficient

namespace Goldbach19.Collision

open AddCircle Finset

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Small initial and step phases keep the amplified orbit sum
within half its length of the constant sum. -/
theorem orbit_chord {a b u v l L M : ℕ} {θ φ : AddCircle (1:ℝ)} {Z : ℝ}
    (hz : 0 < Z) (hl : l < L)
    (hm : ∀ m ∈ range M, (m:ℝ)*L ≤ Z/2)
    (ha : ‖a • θ - b • φ‖ ≤ 1/(8*Z))
    (hu : ‖u • θ - v • φ‖ ≤ 1/(8*Z)) :
    (M:ℝ)/2 ≤ ‖∑ m ∈ range M,
      fourier ((a + l*u : ℕ):ℤ) (m • θ) *
      fourier ((b + l*v : ℕ):ℤ) (m • (-φ))‖ := by
  let t := (a + l*u) • θ + (b + l*v) • (-φ)
  have ht : t = (a • θ - b • φ) + l • (u • θ - v • φ) := by
    dsimp only [t]
    rw [smul_neg, add_smul, add_smul, mul_smul, mul_smul, smul_sub]
    abel
  have ht' : ‖t‖ ≤ (L:ℝ) / (8*Z) := by
    have hl' : (l:ℝ) + 1 ≤ L := by exact_mod_cast Nat.succ_le_of_lt hl
    rw [ht]
    calc
      _ ≤ ‖a • θ - b • φ‖ + ‖l • (u • θ - v • φ)‖ := norm_add_le _ _
      _ ≤ 1 / (8*Z) + l * (1 / (8*Z)) :=
        add_le_add ha (norm_nsmul_le.trans (mul_le_mul_of_nonneg_left hu (by positivity)))
      _ = ((l:ℝ) + 1) / (8*Z) := by ring
      _ ≤ (L:ℝ) / (8*Z) := by gcongr
  have hprod (m : ℕ) :
      fourier ((a + l*u : ℕ):ℤ) (m • θ) *
      fourier ((b + l*v : ℕ):ℤ) (m • (-φ)) = fourier (m:ℤ) t := by
    simp only [fourier_apply, natCast_zsmul, t, smul_add, toCircle_add, Circle.coe_mul]
    rw [smul_comm (a + l*u) m, smul_comm (b + l*v) m]
  simp_rw [hprod]
  have herr : ‖∑ m ∈ range M, (fourier (m:ℤ) t - 1)‖ ≤ ∑ _m ∈ range M, (1/2:ℝ) := by
    refine norm_sum_le_of_le _ fun m hmem => ?_
    calc
      _ ≤ 2 * Real.pi * m * ‖t‖ := fourier_chord m t
      _ ≤ 2 * 4 * m * ((L:ℝ) / (8*Z)) := by gcongr; exact Real.pi_lt_four.le
      _ = (m:ℝ) * L / Z := by ring
      _ ≤ 1 / 2 := (div_le_iff₀ hz).2 (by linarith [hm m hmem])
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at herr
  rw [norm_sub_rev] at herr
  have hlower := (norm_sub_norm_le _ _).trans herr
  rw [Complex.norm_natCast] at hlower
  linarith

#print axioms orbit_chord

end Goldbach19.Collision
