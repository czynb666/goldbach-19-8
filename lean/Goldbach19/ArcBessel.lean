import Goldbach19.ArcCoefficient
import Goldbach19.ArcOverlap
import Goldbach19.GoldbachTransfer

/-! # A finite collision estimate by averaging on arcs -/

namespace Goldbach19.Collision

open GoldbachDensityCircle MeasureTheory Metric AddCircle Finset

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private theorem bessel_neg (E : Finset ℕ) (F : AddCircle (1:ℝ) → ℂ)
    (h : MemLp F 2 haarAddCircle) :
    ∑ m ∈ E, ‖fourierCoeff F (-(m:ℤ))‖^2 ≤ ∫ t, ‖F t‖^2 ∂haarAddCircle := by
  let u : ℕ ↪ ℤ := ⟨fun n => -(n:ℤ),fun i j h => by simpa using h⟩
  have hp := hasSum_sq_fourierCoeff h.toLp
  rw [fourierCoeff_congr_ae h.coeFn_toLp] at hp
  have bound := hp.summable.sum_le_tsum (E.map u) (fun _ _ => sq_nonneg _)
  rw [sum_map,hp.tsum_eq] at bound
  apply bound.trans_eq
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with t ht
  rw [ht]

variable {ι : Type} {R B : ℝ}

noncomputable def arc (a : AddCircle (1:ℝ)) (R : ℝ) (w : ℂ) : AddCircle (1:ℝ) → ℂ :=
  (closedBall a R).indicator (fun _ => w)

theorem arc_coeff (a : AddCircle (1:ℝ)) (R : ℝ) (w : ℂ) (m : ℕ) :
    fourierCoeff (arc a R w) (-(m:ℤ)) =
      w * fourier (m:ℤ) a * fourierCoeff (arc 0 R 1) (-(m:ℤ)) := by
  classical
  have h : arc a R w = fun t => w * arc 0 R 1 (t-a) := by
    funext t
    simp only [arc,Set.indicator_apply,mem_closedBall,dist_eq_norm,sub_zero]
    split <;> simp
  rw [h,fourierCoeff.const_mul, fourierCoeff_translate, neg_neg, mul_assoc]

/-- Bessel before counting overlaps. The unintegrated coordinate can carry a second phase. -/
theorem smooth_bessel (s : Finset ι) (x : ι → AddCircle (1:ℝ)) (w : ι → ℂ)
    (E : Finset ℕ) (hr : 0 < R) (hr' : 2*R ≤ 1)
    (hm : ∀ m ∈ E, (m:ℝ)*R ≤ 1/16) :
    R^2 * ∑ m ∈ E, ‖∑ i ∈ s, w i * fourier (m:ℤ) (x i)‖^2 ≤
      ∫ t, ‖∑ i ∈ s, arc (x i) R (w i) t‖^2 ∂haarAddCircle := by
  let g := fun i => arc (x i) R (w i)
  let F := ∑ i ∈ s, g i
  have hg (i : ι) : MemLp (g i) 2 haarAddCircle :=
    (memLp_const (w i)).indicator measurableSet_closedBall.nullMeasurableSet
  have hF : MemLp F 2 haarAddCircle := by
    unfold F
    rw [show ∑ i ∈ s, g i = fun t => ∑ i ∈ s, g i t from funext fun t => Finset.sum_apply t s g]
    exact memLp_finsetSum s (fun i _ => hg i)
  apply le_trans _ ((bessel_neg E F hF).trans ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro m hme
    unfold F
    rw [fourierCoeff.sum s g (fun i _ => (hg i).integrable (by norm_num)),Finset.sum_apply]
    have hsum : ∑ i ∈ s, fourierCoeff (g i) (-(m:ℤ)) =
        (∑ i ∈ s, w i * fourier (m:ℤ) (x i)) * fourierCoeff (arc 0 R 1) (-(m:ℤ)) := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => arc_coeff (x i) R (w i) m
    rw [hsum,norm_mul,mul_pow]
    rw [mul_comm (R^2)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.le (arc_lower hr hr' (hm m hme)) 2) (sq_nonneg _)
  · unfold F
    simp only [Finset.sum_apply, g, le_refl]

/-- Repeated observations are allowed. A pair is counted once in each direction. -/
theorem arc_bessel (s : Finset ι) (x : ι → AddCircle (1:ℝ)) (w : ι → ℂ)
    (E : Finset ℕ) (hr : 0 < R) (hr' : 2*R ≤ 1)
    (hw : ∀ i ∈ s, ‖w i‖ ≤ B) (hm : ∀ m ∈ E, (m:ℝ)*R ≤ 1/16) :
    R^2 * ∑ m ∈ E, ‖∑ i ∈ s, w i * fourier (m:ℤ) (x i)‖^2 ≤
      2*R * B^2 * ∑ i ∈ s, ((s.filter (fun j => ‖x i - x j‖ ≤ 2*R)).card : ℝ) := by
  exact (smooth_bessel s x w E hr hr' hm).trans (arc_overlap s x w hr hr' hw)

/-- A form with explicit bandwidth, allowing repeated input angles. -/
theorem large_sieve (s : Finset ι) (x : ι → AddCircle (1:ℝ)) (w : ι → ℂ)
    (E : Finset ℕ) {Z : ℝ} (hz : 1 ≤ Z)
    (hw : ∀ i ∈ s, ‖w i‖ ≤ B) (hm : ∀ m ∈ E, (m:ℝ) ≤ Z) :
    ∑ m ∈ E, ‖∑ i ∈ s, w i * fourier (m:ℤ) (x i)‖^2 ≤
      32*Z * B^2 * ∑ i ∈ s, ((s.filter (fun j => ‖x i - x j‖ ≤ 1/(8*Z))).card : ℝ) := by
  let R := 1/(16*Z)
  have hz' : 0 < Z := zero_lt_one.trans_le hz
  have hr : 0 < R := by unfold R; positivity
  have hu : 2*R = 1/(8*Z) := by unfold R; ring
  have ht : 2*R ≤ 1 := by rw [hu,div_le_iff₀ (by positivity)]; linarith
  have hp (m : ℕ) (h : m ∈ E) : (m:ℝ) * R ≤ 1/16 := by
    apply (mul_le_mul_of_nonneg_right (hm m h) hr.le).trans_eq
    unfold R
    field_simp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  have hc := arc_bessel s x w E hr ht hw hp
  rw [hu] at hc
  apply hc.trans_eq
  rw [← mul_assoc,← mul_assoc,show R^2 * (32*Z) = 1/(8*Z) by unfold R; field_simp; ring]

/-- The Cauchy step keeps the same list of weights at every frequency. -/
theorem signed_collision (s : Finset ι) (x : ι → AddCircle (1:ℝ)) (w : ι → ℂ)
    (E : Finset ℕ) (b : ℕ → ℂ) {Z : ℝ} (hz : 1 ≤ Z)
    (hw : ∀ i ∈ s, ‖w i‖ ≤ B) (hm : ∀ m ∈ E, (m:ℝ) ≤ Z) :
    ‖∑ m ∈ E, b m * ∑ i ∈ s, w i * fourier (m:ℤ) (x i)‖^2 ≤
      (∑ m ∈ E, ‖b m‖^2) * (32*Z * B^2 *
        ∑ i ∈ s, ((s.filter (fun j => ‖x i - x j‖ ≤ 1/(8*Z))).card : ℝ)) := by
  let F (m : ℕ) := ∑ i ∈ s, w i * fourier (m:ℤ) (x i)
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul]
  apply (sum_mul_sq_le_sq_mul_sq E (fun m => ‖b m‖) (fun m => ‖F m‖)).trans
  exact mul_le_mul_of_nonneg_left (large_sieve s x w E hz hw hm) (sum_nonneg fun _ _ => sq_nonneg _)

/-- A finite form of the collision step in the bilinear argument.
All short factors and observations use the same long coefficient sequence. -/
theorem bilinear (J : Finset ι) (θ : ι → AddCircle (1:ℝ)) (ρ : ι → ℂ)
    (S E : Finset ℕ) (a b : ℕ → ℂ) {Z : ℝ} (hz : 1 ≤ Z)
    (hρ : ∀ i ∈ J, ‖ρ i‖ ≤ 1) (ha : ∀ s ∈ S, ‖a s‖ ≤ B)
    (hm : ∀ m ∈ E, (m:ℝ) ≤ Z) :
    ‖∑ i ∈ J, ρ i * ∑ s ∈ S, ∑ m ∈ E,
      a s * b m * fourier ((s*m:ℕ):ℤ) (θ i)‖^2 ≤
      (∑ m ∈ E, ‖b m‖^2) * (32*Z * B^2 *
        ∑ p ∈ J ×ˢ S, (((J ×ˢ S).filter (fun q =>
          ‖p.2 • θ p.1 - q.2 • θ q.1‖ ≤ 1/(8*Z))).card : ℝ)) := by
  let x (p : ι × ℕ) := p.2 • θ p.1
  let w (p : ι × ℕ) := ρ p.1 * a p.2
  have hw : ∀ p ∈ J ×ˢ S, ‖w p‖ ≤ B := by
    intro p hp
    obtain ⟨hi,hs⟩ := mem_product.mp hp
    rw [show w p = ρ p.1 * a p.2 from rfl,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hρ _ hi)).trans (ha _ hs)
  apply le_trans _ (signed_collision _ x w E b hz hw hm)
  apply le_of_eq
  congr 2
  simp only [sum_product,mul_sum]
  rw [sum_comm (s := E)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := E)]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro m _
  have h : fourier ((s*m:ℕ):ℤ) (θ i) = fourier (m:ℤ) (s • θ i) := by
    rw [fourier_apply,fourier_apply,Nat.mul_comm s m,natCast_zsmul,natCast_zsmul,mul_smul]
  rw [h]
  change _ = b m * (ρ i * a s * fourier (m:ℤ) (s • θ i))
  ring

end Goldbach19.Collision
