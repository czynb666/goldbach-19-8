import Mathlib

namespace Goldbach19.Collision

open AddCircle MeasureTheory Metric Finset

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Bound the squared norm of the weighted arc sum by the number of ordered
pairs of centres within twice the radius, counting indices with multiplicity. -/
theorem arc_overlap {ι : Type} (s : Finset ι) (x : ι → AddCircle (1:ℝ)) (w : ι → ℂ)
    {R B : ℝ} (hr : 0 < R) (hr' : 2*R ≤ 1) (hw : ∀ i ∈ s, ‖w i‖ ≤ B) :
    (∫ t : AddCircle (1:ℝ), ‖∑ i ∈ s,
      (Metric.closedBall (x i) R).indicator (fun _ => w i) t‖^2 ∂haarAddCircle) ≤
      2*R * B^2 * ∑ i ∈ s, ((s.filter (fun j => ‖x i - x j‖ ≤ 2*R)).card : ℝ) := by
  classical
  rw [integral_haarAddCircle, inv_one, one_smul]
  let near (i : ι) := s.filter (fun j => ‖x i - x j‖ ≤ 2 * R)
  let f (i : ι) := (closedBall (x i) R).indicator (fun _ => B ^ 2 * ((near i).card : ℝ))
  have hf : ∀ i ∈ s, Integrable (f i) volume := fun i _ =>
    (integrable_const _).indicator measurableSet_closedBall
  refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (integrable_finsetSum s hf) ?_) ?_
  · refine Filter.Eventually.of_forall fun t => ?_
    -- Every index active at t sees all the other active indices as neighbours.
    let A := s.filter (fun i => t ∈ closedBall (x i) R)
    have hnear (i : ι) (hi : i ∈ A) : A ⊆ near i := by
      intro j hj
      refine mem_filter.mpr ⟨(mem_filter.mp hj).1, ?_⟩
      rw [← dist_eq_norm, two_mul]
      apply (dist_triangle (x i) t (x j)).trans
      rw [dist_comm (x i) t]
      exact add_le_add (mem_closedBall.mp (mem_filter.mp hi).2)
        (mem_closedBall.mp (mem_filter.mp hj).2)
    have hnorm : ‖∑ i ∈ A, w i‖ ≤ (A.card : ℝ) * B := by
      refine (norm_sum_le A w).trans ?_
      simpa only [sum_const, nsmul_eq_mul] using
        (sum_le_sum fun i hi => hw i (mem_filter.mp hi).1 :
          ∑ i ∈ A, ‖w i‖ ≤ ∑ _i ∈ A, B)
    calc
      _ = ‖∑ i ∈ A, w i‖ ^ 2 := by simp [A, sum_filter, Set.indicator]
      _ ≤ ((A.card : ℝ) * B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = ∑ _i ∈ A, B ^ 2 * (A.card : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ A, B ^ 2 * ((near i).card : ℝ) := by
        apply sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (hnear i hi)))
          (sq_nonneg B)
      _ = ∑ i ∈ s, f i t := by simp [A, f, sum_filter, Set.indicator]
  · rw [integral_finsetSum s hf, Finset.mul_sum]
    apply le_of_eq
    refine sum_congr rfl fun i _ => ?_
    dsimp only [f]
    rw [integral_indicator_const _ measurableSet_closedBall, Measure.real_def,
      AddCircle.volume_closedBall, min_eq_right hr', ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul, ← mul_assoc]

#print axioms arc_overlap

end Goldbach19.Collision
