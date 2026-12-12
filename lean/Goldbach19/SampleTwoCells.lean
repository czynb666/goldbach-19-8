import Goldbach19.SampleTable
import Goldbach19.LiftGraphTable

/-! # Two distinct prime labels determine the observation from their cells -/

namespace Goldbach19.Sample

open AddCircle ArcChoice Collision Finset

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {X K S : ℕ} {ψ : ℝ → ℝ} {δ V P : ℝ} {t : AddCircle (1:ℝ)}
  {J : Finset ℕ} {I : Finset (ℕ × ℕ)}

/-- The nearest integers have zero cross determinant, so division by the
first label recovers the strict width bound without any wraparound. -/
private theorem unscale_close {p q : ℕ} {x : AddCircle (1:ℝ)}
    (h : p.Coprime q) (hK : p + q < K)
    (hp : ‖p • x‖ < 1/(K:ℝ)) (hq : ‖q • x‖ < 1/(K:ℝ)) :
    (p:ℝ) * ‖x‖ < 1/(K:ℝ) := by
  obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, (θ : AddCircle (1:ℝ)) = x := QuotientAddGroup.mk_surjective x
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, UnitAddCircle.norm_eq] at hp hq
  let m := round (p * θ)
  let n := round (q * θ)
  have hk : 0 < (K:ℝ) := Nat.cast_pos.mpr (by omega)
  have hdet : |(((q:ℤ) * m - (p:ℤ) * n : ℤ) : ℝ)| < 1 := by
    calc
      _ = |(p:ℝ) * (q * θ - n) - (q:ℝ) * (p * θ - m)| := by push_cast; ring_nf
      _ ≤ (p:ℝ) * (1/K) + (q:ℝ) * (1/K) := by
        apply (abs_sub _ _).trans
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p),
          abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)]
        exact add_le_add (mul_le_mul_of_nonneg_left hq.le (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left hp.le (Nat.cast_nonneg _))
      _ < 1 := by
        rw [← add_mul, mul_one_div, div_lt_one hk]
        exact_mod_cast hK
  have hd : |(q:ℤ) * m - (p:ℤ) * n| < 1 := by exact_mod_cast hdet
  have he : (q:ℤ) * m = (p:ℤ) * n := by have := abs_lt.mp hd; omega
  obtain ⟨a, ha⟩ := h.isCoprime.dvd_of_dvd_mul_left (show (p:ℤ) ∣ q * m from ⟨n, he⟩)
  have ha' : (m:ℝ) = (p:ℝ) * a := by exact_mod_cast ha
  rw [UnitAddCircle.norm_eq]
  calc
    _ ≤ (p:ℝ) * |θ - a| := mul_le_mul_of_nonneg_left (round_le _ _) (Nat.cast_nonneg _)
    _ = |(p:ℝ) * θ - m| := by
      rw [ha', ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p)]
    _ < 1/(K:ℝ) := hp

/-- On any retained subtable, the two half-open cells fix the grid point. -/
theorem two_cells (hx : 0 < X) (hb : Block ψ X δ t J V P) (hI : I ⊆ table J S)
    (hK : 4*(X:ℝ)/S ≤ K) (hlarge : 4*S < K) :
    Goldbach19.LiftGraph.TwoCells I (bin X K t) := by
  intro i j p q hne hip hjp hiq _ hgp hgq
  obtain ⟨hi, hp⟩ := mem_product.mp (hI hip)
  have hj := (mem_product.mp (hI hjp)).1
  have hq := (mem_product.mp (hI hiq)).2
  have hc := (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hne
  obtain ⟨hs, hpu⟩ := mem_Ico.mp (mem_filter.mp hp).1
  have hqu := (mem_Ico.mp (mem_filter.mp hq).1).2
  have hS : 0 < S := by omega
  have hk : 0 < K := by omega
  have close (r : ℕ) (hr : bin X K t (i,r) = bin X K t (j,r)) :
      ‖r • ((t + sample X i) - (t + sample X j))‖ < 1/(K:ℝ) := by
    rw [smul_sub]
    exact cell_close hk hr
  have hu := unscale_close hc (K:=K) (by omega) (close p hgp) (close q hgq)
  by_contra hij
  have hsep := hb.separated hi hj hij
  rw [dist_eq_norm] at hsep
  apply hu.not_ge
  calc
    1/(K:ℝ) ≤ 1/(4*(X:ℝ)/S) := one_div_le_one_div_of_le (by positivity) hK
    _ = (S:ℝ) * (1/(4*(X:ℝ))) := by rw [one_div_div, mul_one_div]
    _ ≤ _ := mul_le_mul (Nat.cast_le.mpr hs) hsep (by positivity) (Nat.cast_nonneg _)

end Goldbach19.Sample
