import Goldbach19.ArcPacking
import Goldbach19.WeightDecay

/-!
# Uniform extension of the local model to the whole circle

Given the paper's nonincreasing cutoff, the part of the extended model
outside the selected centre is bounded without any prime sum estimate.
-/

namespace Goldbach19.ArcChoice

open GoldbachDensityCircle GoldbachDensity AddCircle Finset MeasureTheory
open ExtendedModel

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Reindex the translated squares by the same labels as the selector. -/
theorem model_by_centres (w : ℕ → ℂ) (Q : ℕ) (t : AddCircle (1 : ℝ)) :
    model w Q t = ∑ j ∈ majorArcIndices Q, translate w j.1 j.2 t := by
  rw [model, Finset.sum_apply, sum_arcIndices]
  have hq : ∑ q ∈ Icc 1 Q, block w q t = ∑ q ∈ range (Q+1), block w q t := by
    apply sum_subset
    · intro q h
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp h).2)
    · intro q h he
      rw [mem_range] at h
      rw [mem_Icc] at he
      have : q = 0 := by omega
      simp [this, block]
  rw [← hq]
  simp only [block, Finset.sum_apply]

variable {ψ : ℝ → ℝ} {X Q : ℕ} {j : ℕ × ℕ} {t : AddCircle (1 : ℝ)}

private theorem translate_bound (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hX : 0 < X) (hj : j ∈ majorArcIndices Q) (hb : 0 < cost j t) :
    ‖translate (weights ψ X) j.1 j.2 t‖ ≤
      ((j.1 : ℝ) / j.1.totient) ^ 2 * (1 / cost j t) ^ 2 := by
  have hjp : 0 < (j.1 : ℝ) := by exact_mod_cast (mem_majorArcIndices.mp hj).1
  have hφ : 0 < (j.1.totient : ℝ) := Nat.cast_pos.mpr
    (Nat.totient_pos.mpr (mem_majorArcIndices.mp hj).1)
  have hd : 0 < |arcCoordinate j t| := pos_of_mul_pos_right hb hjp.le
  have he : t - (arcCenter j : AddCircle (1 : ℝ)) =
      (arcCoordinate j t : AddCircle (1 : ℝ)) := by
    have h := lift_arcCoordinate j t
    rw [AddCircle.coe_add] at h
    exact sub_eq_of_eq_add h.symm
  let F := positiveFrequencySeries (weights ψ X) (arcCoordinate j t : AddCircle (1 : ℝ))
  have hF : ‖F‖ ≤ 1 / |arcCoordinate j t| := by
    have hh := kernel_decay hψ hm hX (coordinate_half j t)
    apply (le_div_iff₀ hd).mpr
    change 2 * |arcCoordinate j t| * ‖F‖ ≤ 1 at hh
    nlinarith only [hh, mul_nonneg hd.le (norm_nonneg F)]
  rw [ExtendedModel.translate, ExtendedModel.square, show (j.1,j.2) = j from rfl, he, norm_mul, norm_pow, norm_div,
    Complex.norm_natCast, norm_pow, ← mul_pow, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ (1 / (j.1.totient : ℝ)) * (1 / |arcCoordinate j t|) :=
      mul_le_mul (div_le_div_of_nonneg_right (norm_moebius_le j.1) hφ.le)
        hF (norm_nonneg _) (by positivity)
    _ = _ := by unfold cost; field_simp

/-- Sum over all omitted centres. There is a logarithmic factor
and the square of the largest denominator-to-totient ratio. -/
theorem other_centres (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hX : 0 < X) (hQ : 0 < Q) {A : ℝ}
    (hA : ∀ q : ℕ, 0 < q → q ≤ Q → (q : ℝ) / q.totient ≤ A)
    (t : AddCircle (1 : ℝ)) :
    ‖localModel ψ X (pick Q) t ^ 2 - model (weights ψ X) Q t‖ ≤
      A ^ 2 * (64 * (Q : ℝ) ^ 2 * Real.log (2 * (Q : ℝ) ^ 2)) := by
  let F := fun i : ℕ × ℕ => translate (weights ψ X) i.1 i.2 t
  have hp := (pick_spec hQ).2 t
  have he : localModel ψ X (pick Q) t ^ 2 = F (pick Q t) := by
    simp only [F, localModel, ExtendedModel.translate, ExtendedModel.square, mul_pow, Prod.mk.eta]
  rw [norm_sub_rev, he, model_by_centres, ← sum_erase_add _ F hp.1, add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (omitted_sum hp hQ) (sq_nonneg A))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hne, hi'⟩ := mem_erase.mp hi
  have hpos : 0 < cost i t := (by positivity : 0 < 1 / (2 * (Q : ℝ))).trans_le
    (hp.other hQ i hi' hne)
  apply (translate_bound hψ hm hX hi' hpos).trans
  have h := mem_majorArcIndices.mp hi'
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (hA i.1 h.1 h.2.1) 2) (sq_nonneg _)

/-- Uniform in the cutoff and in the observation, for every positive
power loss. The right hand side is expressed in the order Q. -/
theorem extension_pointwise {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : ℝ → ℝ), Cutoff ψ → AntitoneOn ψ (Set.Ici 0) →
      ∀ (X Q : ℕ), 0 < X → 0 < Q → ∀ t,
        ‖localModel ψ X (pick Q) t ^ 2 - model (weights ψ X) Q t‖ ≤
          C * (Q : ℝ) ^ (2 + η) := by
  let δ := η / 3
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨B, hB, hφ⟩ := totient_ratio_bound hδ
  refine ⟨B ^ 2 * 64 * (1 + 2/δ), by positivity, ?_⟩
  intro ψ hψ hm X Q hX hQ t
  have hq : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hp : 0 < (Q : ℝ) := by positivity
  have hA (q : ℕ) (hq' : 0 < q) (hqQ : q ≤ Q) :
      (q : ℝ) / q.totient ≤ B * (Q : ℝ) ^ δ := by
    exact (hφ q hq').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hqQ) hδ.le) hB.le)
  have hlog : Real.log (2 * (Q : ℝ) ^ 2) ≤ (1 + 2/δ) * (Q : ℝ) ^ δ := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have h1 := Real.one_le_rpow hq hδ.le
    have ht := Real.log_le_rpow_div hp.le hδ
    rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc]
    linarith
  apply (other_centres hψ hm hX hQ hA t).trans
  calc
    _ ≤ (B * (Q : ℝ) ^ δ) ^ 2 * (64 * (Q : ℝ) ^ 2 * ((1 + 2/δ) * (Q : ℝ) ^ δ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by positivity)) (by positivity)
    _ = _ := by
      rw [show 2 + η = 2 + δ + δ + δ by unfold δ; ring,
        Real.rpow_add hp, Real.rpow_add hp, Real.rpow_add hp, Real.rpow_two]
      ring

/-- The third integral in Bounds follows from the monotonicity of
the cutoff. Its exponent is 2 plus an arbitrary positive loss. -/
theorem extension_integral {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ψ : ℝ → ℝ), Cutoff ψ → AntitoneOn ψ (Set.Ici 0) →
      ∀ X : ℕ, 0 < X →
      let M := localModel ψ X (pick (order X))
      let G := model (weights ψ X) (order X)
      (∫ t, ‖M t ^ 2 - G t‖ ^ 2 ∂haarAddCircle) ≤ K * (X : ℝ) ^ (2 + η) := by
  obtain ⟨C, hC, h⟩ := extension_pointwise hη
  refine ⟨C ^ 2 * (4 : ℝ) ^ (2 + η), by positivity, ?_⟩
  intro ψ hψ hm X hX
  have hQ : 0 < order X := by have := order_ge_two hX; omega
  have hs : (order X : ℝ) ^ 2 ≤ 4 * (X : ℝ) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le
      (Real.sqrt_nonneg (4 * (X : ℝ)))) 2).trans
    exact (Real.sq_sqrt (by positivity)).le
  have hpow : ((order X : ℝ) ^ (2 + η)) ^ 2 ≤ (4 : ℝ) ^ (2 + η) * (X : ℝ) ^ (2 + η) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (Nat.cast_nonneg X),
      ← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm (2 + η),
      Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) hs (by linarith)
  obtain ⟨hsel, hp⟩ := pick_spec hQ
  have hmem := (cell_integrability hψ hX (majorArcIndices (order X))
    (pick (order X)) (fun t => (hp t).1)
    (fun i _ => measurableSet_eq_fun hsel measurable_const)).2.2
  let D := C ^ 2 * (4 : ℝ) ^ (2 + η) * (X : ℝ) ^ (2 + η)
  refine (integral_mono hmem.norm.integrable_sq (integrable_const D) ?_).trans_eq ?_
  · intro t
    apply (pow_le_pow_left₀ (norm_nonneg _) (h ψ hψ hm X _ hX hQ t) 2).trans
    change _ ≤ D
    rw [mul_pow]
    unfold D
    rw [mul_assoc (C ^ 2)]
    exact mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
  · rw [integral_const, probReal_univ, one_smul]

end Goldbach19.ArcChoice
