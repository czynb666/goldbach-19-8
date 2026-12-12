import Goldbach19.PathArithmetic

/-! # Inverse square-root weights for the rows containing one directed edge -/

namespace Goldbach19.RichEdge

open Finset

noncomputable def W (A α : ℝ) (q h : ℤ) : ℝ :=
  (q : ℝ) + |A * ((q : ℝ) * α - h)|

theorem W_pos {A α : ℝ} {q h : ℤ} (hq : 0 < q) : 0 < W A α q h := by
  unfold W
  positivity

/-- The signed determinant divided by the second label of the edge. -/
def edgeIndex (t q₀ h₀ q h : ℤ) : ℤ := (q₀ * h - h₀ * q) / t

variable {s t j q₀ h₀ q h i : ℤ} {S A F T α : ℝ}

theorem edgeIndex_spec {x₀ x : ℤ} (hst : IsCoprime s t)
    (he₀ : s * h₀ - t * x₀ = q₀ * j) (he : s * h - t * x = q * j) :
    q₀ * h - h₀ * q = t * edgeIndex t q₀ h₀ q h := by
  unfold edgeIndex
  rw [mul_comm h₀ q, mul_comm t, Int.ediv_mul_cancel (PathArithmetic.edge_index hst he₀ he)]

/-- On the strip `0 < q ≤ q₀` the determinant has no repeated value.
Only the reference row needs to be reduced. -/
theorem fixed_edge_indices {Q : Finset ℤ} {num : ℤ → ℤ} (hst : IsCoprime s t)
    (he : ∀ r ∈ Q, ∃ x : ℤ, s * num r - t * x = r * j)
    (hq : ∀ r ∈ Q, 0 < r) (href : q₀ ∈ Q) (hmax : ∀ r ∈ Q, r ≤ q₀)
    (hred : IsCoprime (num q₀) q₀) :
    let J := fun r => edgeIndex t q₀ (num q₀) r (num r)
    (∀ r ∈ Q, q₀ * num r - num q₀ * r = t * J r) ∧ Set.InjOn J Q ∧ J q₀ = 0 := by
  obtain ⟨x₀, he₀⟩ := he q₀ href
  let J := fun r => edgeIndex t q₀ (num q₀) r (num r)
  have hJ (r : ℤ) (hr : r ∈ Q) : q₀ * num r - num q₀ * r = t * J r := by
    obtain ⟨x, hx⟩ := he r hr
    exact edgeIndex_spec hst he₀ hx
  refine ⟨hJ, ?_, by simp [edgeIndex, mul_comm q₀]⟩
  intro a ha b hb hab
  have hd : q₀ * num a - num q₀ * a = q₀ * num b - num q₀ * b := by
    rw [hJ a ha, hJ b hb, show J a = J b from hab]
  obtain ⟨m, ⟨hm, _⟩, _⟩ := PathArithmetic.determinant_fiber hred.symm hd
  have hdvd : q₀ ∣ a - b := ⟨m, hm⟩
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
  have ha' := hq a ha
  have hb' := hq b hb
  have hma := hmax a ha
  have hmb := hmax b hb
  omega

/-- The common phase cancels before the triangle inequality is applied. -/
theorem index_weight_bound (α : ℝ) (hA : 0 ≤ A) (ht : 0 ≤ (t : ℝ))
    (hq₀ : 0 < q₀) (hq : 0 < q) (he : q₀ * h - h₀ * q = t * i) :
    A * (t : ℝ) * |(i : ℝ)| ≤ W A α q₀ h₀ * W A α q h := by
  have hq₀' : 0 ≤ (q₀ : ℝ) := by positivity
  have hq' : 0 ≤ (q : ℝ) := by positivity
  have he' : (q₀ : ℝ) * h - (h₀ : ℝ) * q = (t : ℝ) * i := by exact_mod_cast he
  let d₀ := A * ((q₀ : ℝ) * α - h₀)
  let d := A * ((q : ℝ) * α - h)
  have hid : A * (t : ℝ) * i = (q : ℝ) * d₀ - (q₀ : ℝ) * d := by
    unfold d₀ d
    linear_combination -A * he'
  calc
    _ = |A * (t : ℝ) * i| := by rw [abs_mul, abs_of_nonneg (mul_nonneg hA ht)]
    _ ≤ |(q : ℝ) * d₀| + |(q₀ : ℝ) * d| := hid ▸ abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul (q₀ : ℝ), abs_of_nonneg hq₀', abs_of_nonneg hq']
      change _ ≤ ((q₀ : ℝ) + |d₀|) * ((q : ℝ) + |d|)
      nlinarith only [mul_nonneg hq₀' hq', mul_nonneg (abs_nonneg d₀) (abs_nonneg d)]

private theorem sqrt_step {x : ℝ} (hx : 1 ≤ x) :
    1 / √x ≤ 2 * (√x - √(x - 1)) := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hx')).mpr
  nlinarith only [Real.sq_sqrt hx'.le, Real.sq_sqrt (sub_nonneg.mpr hx),
    sq_nonneg (√x - √(x - 1))]

variable {ι : Type*} {I : Finset ι} {J : ι → ℤ} {L : ℝ}

/-- Remove the largest index; all remaining indices lie at least one unit below it. -/
theorem sum_inv_sqrt_pos (hinj : Set.InjOn J I) (hpos : ∀ a ∈ I, 0 < J a)
    (hle : ∀ a ∈ I, (J a : ℝ) ≤ L) :
    ∑ a ∈ I, 1 / √(J a : ℝ) ≤ 2 * √L := by
  classical
  induction I using Finset.strongInductionOn generalizing L with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty]
      positivity
    obtain ⟨a, ha, hm⟩ := exists_max_image I J h
    have hrest (b : ι) (hb : b ∈ I.erase a) : (J b : ℝ) ≤ (J a : ℝ) - 1 := by
      obtain ⟨hne, hb'⟩ := mem_erase.mp hb
      have hne' : J b ≠ J a := fun he => hne (hinj hb' ha he)
      have hba := hm b hb'
      exact_mod_cast (show J b ≤ J a - 1 by omega)
    have hsum := ih (I.erase a) (erase_ssubset ha)
      (fun _ hb _ hc => hinj (mem_of_mem_erase hb) (mem_of_mem_erase hc))
      (fun b hb => hpos b (mem_of_mem_erase hb)) hrest
    have h1 : 1 ≤ (J a : ℝ) := by exact_mod_cast (show 1 ≤ J a from hpos a ha)
    rw [← sum_erase_add _ _ ha]
    linarith only [hsum, sqrt_step h1, Real.sqrt_le_sqrt (hle a ha)]

/-- Sum the two signs separately; absolute values alone need not be injective. -/
theorem sum_inv_sqrt_abs (hinj : Set.InjOn J I) (hne : ∀ a ∈ I, J a ≠ 0)
    (hle : ∀ a ∈ I, |(J a : ℝ)| ≤ L) :
    ∑ a ∈ I, 1 / √|(J a : ℝ)| ≤ 4 * √L := by
  let P := I.filter fun a => 0 < J a
  let N := I.filter fun a => ¬ 0 < J a
  have hp (a : ι) (ha : a ∈ P) : 0 < J a := (mem_filter.mp ha).2
  have hn (a : ι) (ha : a ∈ N) : 0 < -J a := by
    obtain ⟨ha', hna⟩ := mem_filter.mp ha
    have h := hne a ha'
    omega
  have hP : ∑ a ∈ P, 1 / √|(J a : ℝ)| ≤ 2 * √L := by
    calc
      _ = ∑ a ∈ P, 1 / √(J a : ℝ) := by
        refine sum_congr rfl fun a ha => ?_
        rw [abs_of_pos (show 0 < (J a : ℝ) by exact_mod_cast hp a ha)]
      _ ≤ _ := sum_inv_sqrt_pos
        (fun _ ha _ hb => hinj (mem_filter.mp ha).1 (mem_filter.mp hb).1) hp
        (fun a ha => (le_abs_self _).trans (hle a (mem_filter.mp ha).1))
  have hN : ∑ a ∈ N, 1 / √|(J a : ℝ)| ≤ 2 * √L := by
    calc
      _ = ∑ a ∈ N, 1 / √((-J a : ℤ) : ℝ) := by
        refine sum_congr rfl fun a ha => ?_
        rw [Int.cast_neg, abs_of_nonpos (show (J a : ℝ) ≤ 0 by
          exact_mod_cast le_of_not_gt (mem_filter.mp ha).2)]
      _ ≤ _ := by
        apply sum_inv_sqrt_pos (J := fun a => -J a) _ hn
        · intro a ha
          rw [Int.cast_neg]
          exact (neg_le_abs _).trans (hle a (mem_filter.mp ha).1)
        · intro a ha b hb hab
          exact hinj (mem_filter.mp ha).1 (mem_filter.mp hb).1 (neg_injective hab)
  rw [← sum_filter_add_sum_filter_not I (fun a => 0 < J a)]
  exact (add_le_add hP hN).trans_eq (by ring)

/-- Nonzero indices contribute only the area term. -/
theorem weighted_nonzero_sum {w : ι → ℝ} {B D : ℝ} (hB : 0 < B) (hD : 0 < D)
    (hinj : Set.InjOn J I) (hne : ∀ a ∈ I, J a ≠ 0)
    (hw : ∀ a ∈ I, 0 < w a ∧ w a ≤ B)
    (hsize : ∀ a ∈ I, D * |(J a : ℝ)| ≤ B * w a) :
    ∑ a ∈ I, 1 / √(w a) ≤ 4 * B ^ (3 / 2 : ℝ) / D := by
  let R := B / D
  have hR : 0 < R := div_pos hB hD
  have hJ (a : ι) (ha : a ∈ I) : |(J a : ℝ)| ≤ R * w a := by
    unfold R
    rw [div_mul_eq_mul_div, le_div_iff₀ hD, mul_comm]
    exact hsize a ha
  have hsum := sum_inv_sqrt_abs hinj hne fun a ha =>
    (hJ a ha).trans (mul_le_mul_of_nonneg_left (hw a ha).2 hR.le)
  calc
    _ ≤ ∑ a ∈ I, √R * (1 / √|(J a : ℝ)|) := by
      refine sum_le_sum fun a ha => ?_
      have hj : 0 < |(J a : ℝ)| := abs_pos.mpr (by exact_mod_cast hne a ha)
      rw [← mul_div_assoc, mul_one,
        div_le_div_iff₀ (Real.sqrt_pos.mpr (hw a ha).1) (Real.sqrt_pos.mpr hj), one_mul,
        ← Real.sqrt_mul hR.le]
      exact Real.sqrt_le_sqrt (hJ a ha)
    _ ≤ √R * (4 * √(R * B)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
    _ = 4 * (√R * √R) * √B := by rw [Real.sqrt_mul hR.le]; ring
    _ = _ := by
      rw [Real.mul_self_sqrt hR.le, Real.sqrt_eq_rpow,
        show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hB, Real.rpow_one]
      unfold R
      ring

/-- Fixed directed edge with common labels and common rounding integer `j`.
The set `Q` may be any subset of its active rows, including the empty set. -/
theorem fixed_edge_sum {Q : Finset ℤ} {num : ℤ → ℤ}
    (hS : 0 < S) (hA : 0 < A) (hF : 0 < F) (hT : 0 < T)
    (ht : S ≤ (t : ℝ)) (hst : IsCoprime s t)
    (hq : ∀ r ∈ Q, 0 < r) (hred : ∀ r ∈ Q, IsCoprime (num r) r)
    (he : ∀ r ∈ Q, ∃ x : ℤ, s * num r - t * x = r * j)
    (hlo : ∀ r ∈ Q, T / 13 ≤ W A α r (num r))
    (hhi : ∀ r ∈ Q, W A α r (num r) ≤ 13 * F) :
    ∑ r ∈ Q, 1 / √(W A α r (num r)) ≤
      √(13 / T) + 4 * (13 * F) ^ (3 / 2 : ℝ) / (S * A) := by
  rcases Q.eq_empty_or_nonempty with h | h
  · rw [h, sum_empty]
    positivity
  obtain ⟨q₀, href, hmax⟩ := exists_max_image Q id h
  let J := fun r => edgeIndex t q₀ (num q₀) r (num r)
  let w := fun r => W A α r (num r)
  obtain ⟨hdet, hinj, hzero⟩ := fixed_edge_indices hst he hq href hmax (hred q₀ href)
  have hw (r : ℤ) (hr : r ∈ Q) : 0 < w r := W_pos (hq r hr)
  have hbase : 1 / √(w q₀) ≤ √(13 / T) := by
    rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
    apply Real.sqrt_le_sqrt
    apply (div_le_div_iff₀ (hw q₀ href) hT).mpr
    change (1 : ℝ) * T ≤ 13 * W A α q₀ (num q₀)
    linarith only [hlo q₀ href]
  have hsize (r : ℤ) (hr : r ∈ Q) : S * A * |(J r : ℝ)| ≤ 13 * F * w r := by
    calc
      _ ≤ A * (t : ℝ) * |(J r : ℝ)| := by
        rw [mul_comm S A]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hA.le) (abs_nonneg _)
      _ ≤ w q₀ * w r := index_weight_bound α hA.le (hS.le.trans ht)
        (hq q₀ href) (hq r hr) (hdet r hr)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hhi q₀ href) (hw r hr).le
  rw [← sum_erase_add _ _ href, add_comm]
  refine add_le_add hbase (weighted_nonzero_sum (J := J) (w := w) (by positivity)
    (mul_pos hS hA) ?_ ?_ ?_ ?_)
  · exact fun _ ha _ hb => hinj (mem_of_mem_erase ha) (mem_of_mem_erase hb)
  · intro r hr heq
    obtain ⟨hne, hr'⟩ := mem_erase.mp hr
    exact hne (hinj hr' href (heq.trans hzero.symm))
  · exact fun r hr => ⟨hw r (mem_of_mem_erase hr), hhi r (mem_of_mem_erase hr)⟩
  · exact fun r hr => hsize r (mem_of_mem_erase hr)

variable {Q : Finset ℤ} {num : ℤ → ℤ}

/-- Cubic cutoff, in the inverse real-power notation. -/
theorem fixed_edge_sum_cube
    (hS : 0 < S) (hA : 0 < A) (hF : 0 < F)
    (ht : S ≤ (t : ℝ)) (hst : IsCoprime s t)
    (hq : ∀ r ∈ Q, 0 < r) (hred : ∀ r ∈ Q, IsCoprime (num r) r)
    (he : ∀ r ∈ Q, ∃ x : ℤ, s * num r - t * x = r * j)
    (hlo : ∀ r ∈ Q, S ^ 3 / 13 < W A α r (num r))
    (hhi : ∀ r ∈ Q, W A α r (num r) ≤ 13 * F) :
    ∑ r ∈ Q, W A α r (num r) ^ (-1 / 2 : ℝ) ≤
      √(13 / S ^ 3) + 4 * (13 * F) ^ (3 / 2 : ℝ) / (S * A) := by
  refine le_trans (le_of_eq ?_) (fixed_edge_sum (T := S ^ 3) hS hA hF (by positivity)
    ht hst hq hred he (fun r hr => (hlo r hr).le) hhi)
  refine sum_congr rfl fun r hr => ?_
  rw [neg_div, Real.rpow_neg (W_pos (hq r hr)).le, ← Real.sqrt_eq_rpow, one_div]

open scoped Classical

/-- Exchange the active denominator rows at a fixed vertex with the ambient
outgoing edges. The degree of each row is counted without any regularity assumption. -/
theorem degree_sum {E : Finset ι} {row : ℤ → Finset ι} {w : ℤ → ℝ} {C : ℝ}
    (hrow : ∀ r ∈ Q, row r ⊆ E)
    (hedge : ∀ e ∈ E, ∑ r ∈ Q with e ∈ row r, w r ≤ C) :
    ∑ r ∈ Q, ((row r).card : ℝ) * w r ≤ (E.card : ℝ) * C := by
  calc
    _ = ∑ r ∈ Q, ∑ e ∈ E with e ∈ row r, w r := by
      refine sum_congr rfl fun r hr => ?_
      rw [filter_mem_eq_inter, inter_eq_right.mpr (hrow r hr), sum_const, nsmul_eq_mul]
    _ = ∑ e ∈ E, ∑ r ∈ Q with e ∈ row r, w r := by
      simp only [sum_filter]
      rw [sum_comm]
    _ ≤ ∑ _e ∈ E, C := sum_le_sum hedge
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Sum the last inequality of (24) over the active denominators at one vertex.
Each edge has its own label pair and rounding integer, independent of the row. -/
theorem through_sum {E : Finset ι} {row : ℤ → Finset ι} {M : ℤ → ℕ} {G Z : ℝ}
    (hS : 0 < S) (hA : 0 < A) (hF : 0 < F) (hGZ : 0 ≤ G * Z)
    (hq : ∀ r ∈ Q, 0 < r) (hred : ∀ r ∈ Q, IsCoprime (num r) r)
    (hlo : ∀ r ∈ Q, S ^ 3 / 13 < W A α r (num r))
    (hhi : ∀ r ∈ Q, W A α r (num r) ≤ 13 * F)
    (hrow : ∀ r ∈ Q, row r ⊆ E)
    (he : ∀ e ∈ E, ∃ s t j : ℤ, S ≤ (t : ℝ) ∧ IsCoprime s t ∧
      ∀ r ∈ Q, e ∈ row r → ∃ x : ℤ, s * num r - t * x = r * j)
    (hM : ∀ r ∈ Q, (M r : ℝ) ≤ 2 ^ 38 * (row r).card * S ^ 2 *
      √(G * Z / W A α r (num r))) :
    ∑ r ∈ Q, (M r : ℝ) ≤ 2 ^ 38 * S ^ 2 * √(G * Z) * E.card *
      (√(13 / S ^ 3) + 4 * (13 * F) ^ (3 / 2 : ℝ) / (S * A)) := by
  let w := fun r => 1 / √(W A α r (num r))
  let C := √(13 / S ^ 3) + 4 * (13 * F) ^ (3 / 2 : ℝ) / (S * A)
  have hb (e : ι) (he' : e ∈ E) : ∑ r ∈ Q with e ∈ row r, w r ≤ C := by
    obtain ⟨s, t, j, ht, hst, hex⟩ := he e he'
    exact fixed_edge_sum (T := S ^ 3) (j := j) hS hA hF (by positivity) ht hst
      (fun r hr => hq r (mem_filter.mp hr).1)
      (fun r hr => hred r (mem_filter.mp hr).1)
      (fun r hr => hex r (mem_filter.mp hr).1 (mem_filter.mp hr).2)
      (fun r hr => (hlo r (mem_filter.mp hr).1).le)
      (fun r hr => hhi r (mem_filter.mp hr).1)
  let c := 2 ^ 38 * S ^ 2 * √(G * Z)
  calc
    _ ≤ ∑ r ∈ Q, c * ((row r).card * w r) := by
      refine sum_le_sum fun r hr => (hM r hr).trans_eq ?_
      unfold c w
      rw [Real.sqrt_div hGZ]
      ring
    _ ≤ c * ((E.card : ℝ) * C) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (degree_sum hrow hb) (by unfold c; positivity)
    _ = _ := (mul_assoc _ _ _).symm

#print axioms fixed_edge_indices
#print axioms index_weight_bound
#print axioms fixed_edge_sum
#print axioms fixed_edge_sum_cube
#print axioms through_sum

end Goldbach19.RichEdge
