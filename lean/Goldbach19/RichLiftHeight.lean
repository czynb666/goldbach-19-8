import Goldbach19.RichLiftSample
import Goldbach19.RichDenVertex

/-! # Lower heights from the original reduced arcs, and folded grid counts -/

namespace Goldbach19.RichLift

open AddCircle ArcChoice ExtendedModel Finset GoldbachDensityCircle

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- If `0 < k < d`, the nearest integer to `k*θ` cannot give the same
rational as `a/d`, even after translating the latter by an integer. -/
theorem rational_height {θ Q Y : ℝ} {a d : ℕ}
    (hQ : 0 < Q) (hY : Q ^ 2 = Y) (hd : (d : ℝ) ≤ Q) (ha : a.Coprime d)
    (hθ : d * err (θ - (a : ℝ) / d) ≤ 1 / Q) (k : ℤ) (hk : 0 < k) :
    (d : ℝ) ≤ k + Y * err (k * θ) := by
  rcases le_or_gt (d : ℤ) k with h | h
  · have hd' : (d : ℝ) ≤ k := by exact_mod_cast h
    exact hd'.trans (le_add_of_nonneg_right (mul_nonneg (hY ▸ sq_nonneg Q) (err_nonneg _)))
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hk.trans h
  let n := round (θ - (a : ℝ) / d)
  let m := round (k * θ)
  let D := (d : ℤ) * (m - k * n) - k * a
  have hD : D ≠ 0 := by
    intro he
    have hdv : (d : ℤ) ∣ k * a := ⟨m - k * n, (sub_eq_zero.mp he).symm⟩
    have hk0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (ha.symm.isCoprime.dvd_of_dvd_mul_right hdv) (by omega)
    exact hk.ne' hk0
  have hlo : 1 ≤ |(D : ℝ)| := by exact_mod_cast (show (1 : ℤ) ≤ |D| from abs_pos.mpr hD)
  have hu : 1 ≤ (k : ℝ) * (1 / Q) + (d : ℝ) * err (k * θ) := by
    apply hlo.trans
    have he : (D : ℝ) = (k : ℝ) * (d * (θ - (a : ℝ) / d - n)) - d * (k * θ - m) := by
      unfold D
      push_cast
      field_simp
      ring
    rw [he]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul (d : ℝ), abs_mul (d : ℝ), abs_of_pos hk', abs_of_pos hd']
    exact add_le_add (mul_le_mul_of_nonneg_left hθ hk'.le) le_rfl
  refine hd.trans ?_
  calc
    Q = 1 * Q := by ring
    _ ≤ ((k : ℝ) * (1 / Q) + d * err (k * θ)) * Q := mul_le_mul_of_nonneg_right hu hQ.le
    _ = k + ((d : ℝ) * Q) * err (k * θ) := by field_simp
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hd hQ.le).trans_eq (by rw [← sq, hY])) (err_nonneg _))

variable {X K N i : ℕ} {B δ V P G : ℝ} {ψ : ℝ → ℝ} {t : AddCircle (1 : ℝ)}
  {T : Finset ℕ} {I : Finset (ℕ × ℕ)}

theorem sample_height (hx : 0 < X) (hb : Block ψ X δ t T V P) (hi : i ∈ T)
    (k : ℤ) (hk : 0 < k) : P ≤ k + 4 * (X : ℝ) * err (k * point X t i) := by
  let x := t + sample X i
  let a := pick (order X) x
  have hQ := order_ge_two hx
  obtain ⟨_, hd, _, ha⟩ := mem_majorArcIndices.mp ((pick_spec (show 0 < order X by omega)).2 x).1
  have hd' : (a.1 : ℝ) ≤ Real.sqrt (4 * (X : ℝ)) :=
    (Nat.cast_le.mpr hd).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have he : x - (arcCenter a : AddCircle (1 : ℝ)) = (arcCoordinate a x : AddCircle (1 : ℝ)) := by
    have h := lift_arcCoordinate a x
    rw [AddCircle.coe_add] at h
    exact sub_eq_of_eq_add h.symm
  refine ((hb.2.2.2 i hi).2.2.2.1).trans (rational_height (by positivity)
    (Real.sq_sqrt (by positivity)) hd' ha ?_ k hk)
  rw [err_eq_norm, AddCircle.coe_sub, point_coe]
  change (a.1 : ℝ) * ‖x - (arcCenter a : AddCircle (1 : ℝ))‖ ≤ _
  rw [he, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
    (by rw [abs_one]; exact coordinate_half _ _)]
  exact (widths hx x).1

theorem sample_lifted_height {p q : ℕ} {z : ℕ × ℕ} {A : ℝ}
    (hb : Block ψ X δ t T V P) (hI : I ⊆ Sample.table T N)
    (H : Scales (N : ℝ) B (4 * (X : ℝ))) (hK : 1024 * B ≤ K)
    (hA : A = B * p * q) (h : p.Coprime q)
    (hz : z ∈ LiftGraph.vertices T I (Sample.bin X K t) (p, q)) :
    ∀ k u : ℤ, 0 < k → P / 3 ≤ RichDen.W A ((sampleGrid hb hI H hK).angle h z) k u := by
  obtain ⟨⟨hi, _⟩, _, h₁, _, _⟩ := LiftGraph.mem_vertices.mp hz
  have hp := (band_label (mem_product.mp (hI h₁)).2).lower
  have hY : 4 * (X : ℝ) * q ≤ A := by
    rw [hA, H.grid, mul_comm (N : ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp H.bpos.le) (Nat.cast_nonneg _)
  have hx : 0 < X := Nat.cast_pos.mp (pos_of_mul_pos_right H.ypos (by norm_num))
  refine RichDen.lifted_height H.ypos hY ((sampleGrid hb hI H hK).projects h hz).left ?_
  intro k hk
  exact (half_le_self (zero_le_one.trans hb.2.2.1)).trans (sample_height hx hb hi k hk)

/-- The same representatives give the folded counts, with no sample loss. -/
theorem sample_folded (hV : 0 < V) (hc : Critical X δ t T V P)
    (hG : 4 * (X : ℝ) ^ (δ / 4) * (4 * X) ≤ G * V ^ 2) :
    RichDen.Folded T (point X t) (4 * (X : ℝ)) G := by
  classical
  intro k hk hk' b hb
  lift k to ℕ using hk.le
  have hn : 0 < k := by exact_mod_cast hk
  have hu : k ≤ 4 * X := by exact_mod_cast hk'
  have h := hc.2.2.2.2 k b hn hu hb
  have he (i : ℕ) : |((k : ℤ) : ℝ) * point X t i - round (((k : ℤ) : ℝ) * point X t i)| =
      ‖k • (t + sample X i)‖ := by
    rw [Int.cast_natCast, ← point_coe X t i, ← AddCircle.coe_nsmul, nsmul_eq_mul, UnitAddCircle.norm_eq]
  simp_rw [he, Int.cast_natCast]
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hV)).mp
  apply h.trans
  have hmul := mul_le_mul_of_nonneg_right hG (show 0 ≤ (k : ℝ) + 4 * X * b by positivity)
  linarith only [hmul]

#print axioms rational_height
#print axioms sample_height
#print axioms sample_lifted_height
#print axioms sample_folded

end Goldbach19.RichLift
