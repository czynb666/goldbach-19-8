import Goldbach19.DampedShift
import Goldbach19.DampedAbel

/-! # The actual cutoff discrepancy on short arcs under primitive Dirichlet GRH -/

namespace Goldbach19.Damped

open GoldbachDensity GoldbachDensityCircle ExtendedModel ArcChoice ArithmeticFunction
open AddCircle Finset MeasureTheory
open scoped NNReal

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def atom (i : ℕ × ℕ) (b : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else
    (vonMangoldt n : ℂ) * fourier (n : ℤ) ((b + arcCenter i : ℝ) : AddCircle (1:ℝ)) -
      amplitude i.1 * fourier (n : ℤ) (b : AddCircle (1:ℝ))

theorem atom_series {X : ℝ} (hx : 1 ≤ X) (i : ℕ × ℕ) (b : ℝ) (t : AddCircle (1:ℝ)) :
    Summable (fun n => ‖damp X (atom i b) n‖) ∧
    positiveFrequencySeries (damp X (atom i b)) t = error X i b t := by
  let v (n : ℕ) := mangoldtWeight X n *
    fourier (n:ℤ) (t + ((b + arcCenter i : ℝ) : AddCircle (1:ℝ)))
  let w (n : ℕ) := (rate X : ℂ)^n * fourier (n:ℤ) (t + (b : AddCircle (1:ℝ)))
  have hx' : 0 < X := by linarith
  have hv : Summable v := Summable.of_norm (by simpa [v] using mangoldtWeight_summable hx)
  have hw : Summable w := Summable.of_norm (by simpa [w] using geom_summable hx')
  have hd := hv.sub (hw.mul_left (amplitude i.1))
  have he (n : ℕ) : damp X (atom i b) n * fourier (n:ℤ) t =
      if n = 0 then 0 else v n - amplitude i.1 * w n := by
    by_cases h : n = 0
    · simp [h,damp,atom]
    rw [ite_eq_right h, damp, atom, ite_eq_right h]
    simp only [v,w,mangoldtWeight,← rate_pow,Complex.ofReal_mul,Complex.ofReal_pow,
      fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul]
    ring
  constructor
  · apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hd.norm
    intro n
    have hn := congrArg norm (he n)
    simp only [norm_mul, fourier_apply, Circle.norm_coe, mul_one] at hn
    rw [hn]
    split_ifs
    · rw [norm_zero]
      exact norm_nonneg _
    · exact le_rfl
  have hz : v 0 - amplitude i.1 * w 0 = -amplitude i.1 := by
    simp [v,w,mangoldtWeight]
  have H := hd.tsum_eq_add_tsum_ite 0
  rw [hv.tsum_sub (hw.mul_left _), tsum_mul_left, hz] at H
  rw [error, ← geom_eq hx', positiveFrequencySeries]
  simp_rw [he]
  change _ = (∑' n, v n) - amplitude i.1 * ((∑' n, w n) - 1)
  linear_combination -H

variable {ψ : ℝ → ℝ} {X : ℕ}

theorem atom_sum (hψ : Cutoff ψ) (hx : 0 < X) (cell : AddCircle (1:ℝ) → ℕ × ℕ)
    (t : AddCircle (1:ℝ)) :
    discrepancy ψ X cell t = ∑ j ∈ range (4*X), (ψ ((j:ℝ)/(4*X)) : ℂ) *
      atom (cell t) (arcCoordinate (cell t) t) j := by
  let i := cell t
  have ht := lift_arcCoordinate i t
  have hb : t - (arcCenter i : AddCircle (1:ℝ)) = (arcCoordinate i t : AddCircle (1:ℝ)) := by
    rw [AddCircle.coe_add] at ht
    exact sub_eq_of_eq_add ht.symm
  have hz (j : ℕ) (hj : j ∉ range (4*X)) : weights ψ X j = 0 := by
    have hh : (4 : ℝ) * X ≤ j := by exact_mod_cast (not_lt.mp (mt mem_range.mpr hj))
    simp [weights, hψ.zero _ ((one_le_div (by positivity : 0 < (4 : ℝ) * X)).mpr hh)]
  rw [discrepancy,localModel,positiveFrequencySeries, positiveFrequencySeries,
    tsum_eq_sum (s := range (4*X)) (fun j hj => by simp [primeWeights,hz j hj]),
    tsum_eq_sum (s := range (4*X)) (fun j hj => by simp [hz j hj]), mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = 0
  · simp [h,primeWeights,weights,atom]
  simp only [atom, h, ite_false, primeWeights, weights]
  unfold i at ht hb
  rw [ht,hb]
  unfold amplitude
  ring

theorem short_error_lipschitz (hg : DirichletGRH) (hψ : Cutoff ψ)
    {K : ℝ≥0} (hK : LipschitzOnWith K ψ (Set.Icc 0 1)) : ShortError ψ := by
  obtain ⟨C,hc,h⟩ := shifted hg
  refine ⟨(K:ℝ) * Real.exp 4 * 68 * C, 4096, ?_⟩
  intro X hX t hs
  have hx : 0 < X := by omega
  have hX' : 4096 ≤ (X:ℝ) := by exact_mod_cast hX
  have h1 : 1 ≤ (X:ℝ) := by linarith
  let i := pick (order X) t
  let b := arcCoordinate i t
  have hq := order_ge_two hx
  obtain ⟨hi, _, _, ha⟩ := mem_majorArcIndices.mp ((pick_spec (show 0 < order X by omega)).2 t).1
  rw [atom_sum hψ hx]
  apply cutoff_bound hψ hK hX (atom_series h1 i b 0).1 hc.le
  intro s
  rw [(atom_series h1 i b _).2]
  exact h X i b s hX' hi ha hs.1 hs.2

theorem short_error (hg : DirichletGRH) (hψ : Cutoff ψ)
    (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1)) : ShortError ψ := by
  obtain ⟨_,hK⟩ := hreg.exists_lipschitzOnWith (by simp) (convex_Icc 0 1) isCompact_Icc
  exact short_error_lipschitz hg hψ hK

end Goldbach19.Damped
