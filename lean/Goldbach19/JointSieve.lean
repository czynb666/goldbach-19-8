import Goldbach19.ArcBessel

/-! # A two-coordinate large sieve with multiplicity

We smooth the second coordinate, apply the one-coordinate estimate on each
active set and integrate. Only pairs close in both coordinates contribute.
All multiplicities are retained, including repetitions of the same point. -/

namespace Goldbach19.Collision

open MeasureTheory Metric AddCircle Finset

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ι : Type} {D R : ℝ}

private theorem slice_bound (s : Finset ι) (x y : ι → AddCircle (1:ℝ))
    (E : Finset ℕ) (hd : 1 ≤ D) (he : ∀ a ∈ E, (a:ℝ) ≤ D)
    (t : AddCircle (1:ℝ)) :
    (∑ a ∈ E, ‖∑ i ∈ s, arc (y i) R (fourier (a:ℤ) (x i)) t‖^2) ≤
    32*D * ∑ i ∈ s, (closedBall (y i) R).indicator (fun _ =>
      ((s.filter (fun j => ‖x i - x j‖ ≤ 1/(8*D) ∧ ‖y i - y j‖ ≤ 2*R)).card:ℝ)) t := by
  classical
  let A := s.filter (fun i => t ∈ closedBall (y i) R)
  have hsub (i : ι) (hi : i ∈ A) :
      (A.filter (fun j => ‖x i - x j‖ ≤ 1/(8*D))) ⊆
      s.filter (fun j => ‖x i - x j‖ ≤ 1/(8*D) ∧ ‖y i - y j‖ ≤ 2*R) := by
    intro j hj
    obtain ⟨hj,hx⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨(mem_filter.mp hj).1,hx,?_⟩
    rw [← dist_eq_norm,two_mul]
    apply (dist_triangle (y i) t (y j)).trans
    rw [dist_comm (y i) t]
    exact add_le_add (mem_closedBall.mp (mem_filter.mp hi).2) (mem_closedBall.mp (mem_filter.mp hj).2)
  have hs := large_sieve A x (fun _ => 1) E hd
    (B := 1) (fun _ _ => norm_one.le) he
  simp only [one_mul,one_pow,mul_one] at hs
  have eq (a : ℕ) :
      ∑ i ∈ s, arc (y i) R (fourier (a:ℤ) (x i)) t =
        ∑ i ∈ A, fourier (a:ℤ) (x i) := by
    simp only [A, arc, sum_filter, Set.indicator_apply]
  simp_rw [eq]
  apply hs.trans
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  calc
    _ ≤ ∑ i ∈ A, ((s.filter (fun j =>
          ‖x i - x j‖ ≤ 1/(8*D) ∧ ‖y i - y j‖ ≤ 2*R)).card:ℝ) :=
      sum_le_sum fun i hi => Nat.cast_le.mpr (card_le_card (hsub i hi))
    _ = _ := by simp only [A,sum_filter,Set.indicator_apply]

private theorem slice_integrable (s : Finset ι) (y : ι → AddCircle (1:ℝ)) (w : ι → ℂ) :
    Integrable (fun t => ‖∑ i ∈ s, arc (y i) R (w i) t‖^2) haarAddCircle := by
  have h : MemLp (fun t => ∑ i ∈ s, arc (y i) R (w i) t) (↑(2:ℕ)) haarAddCircle := by
    apply memLp_finsetSum
    exact fun i _ => (memLp_const (w i)).indicator measurableSet_closedBall.nullMeasurableSet
  exact h.integrable_norm_pow (by decide)

/-- Two natural frequency sets below D, with multiplicities for the input points. -/
theorem joint_sieve (s : Finset ι) (x y : ι → AddCircle (1:ℝ)) (E F : Finset ℕ)
    (hd : 1 ≤ D) (he : ∀ a ∈ E, (a:ℝ) ≤ D) (hf : ∀ b ∈ F, (b:ℝ) ≤ D) :
    (∑ a ∈ E, ∑ b ∈ F,
      ‖∑ i ∈ s, fourier (a:ℤ) (x i) * fourier (b:ℤ) (y i)‖^2) ≤
    (32*D)^2 * ∑ i ∈ s, ((s.filter (fun j =>
      ‖x i - x j‖ ≤ 1/(8*D) ∧ ‖y i - y j‖ ≤ 1/(8*D))).card:ℝ) := by
  classical
  let R := 1/(16*D)
  have hD := zero_lt_one.trans_le hd
  have hr : 0 < R := by unfold R; positivity
  have hu : 2*R = 1/(8*D) := by unfold R; ring
  have ht : 2*R ≤ 1 := by rw [hu,div_le_iff₀ (by positivity)]; linarith
  have hp (b : ℕ) (h : b ∈ F) : (b:ℝ) * R ≤ 1/16 := by
    apply (mul_le_mul_of_nonneg_right (hf b h) hr.le).trans_eq
    unfold R
    field_simp
  let K (i : ι) := ((s.filter (fun j =>
    ‖x i - x j‖ ≤ 1/(8*D) ∧ ‖y i - y j‖ ≤ 2*R)).card:ℝ)
  let g (i : ι) := (closedBall (y i) R).indicator (fun _ => K i)
  let f (a : ℕ) (t : AddCircle (1:ℝ)) :=
    ‖∑ i ∈ s, arc (y i) R (fourier (a:ℤ) (x i)) t‖^2
  have hi : ∀ a ∈ E, Integrable (f a) haarAddCircle :=
    fun a _ => slice_integrable s y (fun i => fourier (a:ℤ) (x i))
  have hg : ∀ i ∈ s, Integrable (g i) haarAddCircle :=
    fun i _ => (integrable_const _).indicator measurableSet_closedBall
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  rw [mul_sum]
  calc
    _ ≤ ∑ a ∈ E, ∫ t, f a t ∂haarAddCircle :=
      sum_le_sum fun a _ => smooth_bessel s y (fun i => fourier (a:ℤ) (x i)) F hr ht hp
    _ = ∫ t, ∑ a ∈ E, f a t ∂haarAddCircle := (integral_finsetSum E hi).symm
    _ ≤ ∫ t, 32*D * ∑ i ∈ s, g i t ∂haarAddCircle :=
      integral_mono (integrable_finsetSum E hi) ((integrable_finsetSum s hg).const_mul _)
        (fun t => slice_bound s x y E hd he t)
    _ = 32*D * (2*R * ∑ i ∈ s, K i) := by
      rw [integral_const_mul,integral_finsetSum s hg]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      dsimp only [g]
      rw [integral_haarAddCircle,inv_one,one_smul,integral_indicator_const _ measurableSet_closedBall,
        Measure.real_def,AddCircle.volume_closedBall,min_eq_right ht,
        ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
    _ = _ := by
      have hh : 32*D*(2*R) = R^2*(32*D)^2 := by unfold R; field_simp; ring
      rw [← mul_assoc,hh,mul_assoc]
      simp only [K,hu]

end Goldbach19.Collision
