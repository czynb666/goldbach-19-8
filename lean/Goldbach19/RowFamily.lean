import Goldbach19.GraphBounds
import Goldbach19.EndpointPowers

/-!
# From finite denominator rows to the last exponent comparison

Fix a dyadic W. Each row has its own vertex set, labelled edges, selected paths
and exclusion count. The bounds N, L and the guaranteed number D of partners
are uniform in the denominator. The sum counts paths with their assigned row.

`sum_bound` has no asymptotic hypotheses. `limiting_bound` takes separate
power estimates for the counts and derives the row input to `Params.no_excess`.
Constructing the rows and proving those estimates remain external.
-/

namespace Goldbach19

open GraphBounds
open scoped Classical

/-- The cap is on all separated paths of the enlarged row, including rotated
paths outside the selected set. Only middle vertices are needed in the count. -/
structure RowFamily (ι V A : Type*) where
  denoms : Finset ι
  verts : ι → Finset V
  out : ι → Row V A
  selected : ι → Finset (GraphBounds.Path V A)
  bad : ι → ℕ
  N : ℕ
  L : ℕ
  D : ℕ
  hsize : ∀ q ∈ denoms, (verts q).card ≤ N
  hm : ∀ q ∈ denoms, ∀ p ∈ selected q, p.z ∈ verts q
  hrow : ∀ q ∈ denoms, ∀ p ∈ selected q, InRow (out q) p
  hsep : ∀ q ∈ denoms, ∀ p ∈ selected q, Separated p
  hrich : ∀ q ∈ denoms, ∀ p ∈ selected q, D + bad q ≤ (sameEnds (selected q) p).card
  hbad : ∀ q ∈ denoms, ∀ p ∈ selected q,
    ((sameEnds (selected q) p).filter fun r => ¬ Compatible p r).card ≤ bad q
  hcap : ∀ q ∈ denoms, ∀ x ∈ verts q, ∀ y ∈ verts q, (between (out q) x y).card ≤ L

namespace RowFamily

variable {ι V A : Type*} (F : RowFamily ι V A)

def edgeCount (q : ι) : ℕ := ∑ z ∈ F.verts q, (F.out q z).card

def totalEdges : ℕ := ∑ q ∈ F.denoms, F.edgeCount q

def totalPaths : ℕ := ∑ q ∈ F.denoms, (F.selected q).card

/-- Summing the variable-degree row inequalities costs no factor counting
denominators. This also covers empty families and a zero partner bound. -/
theorem sum_bound :
    F.D * F.totalPaths ^ 2 ≤ F.N * F.L ^ 2 * F.totalEdges ^ 2 := by
  by_cases hD : F.D = 0
  · simp [hD]
  let K := F.N * F.L ^ 2
  have local_sq : ∀ q ∈ F.denoms, (F.D * (F.selected q).card) ^ 2 ≤
      F.D * F.edgeCount q * (K * F.edgeCount q) := by
    intro q hq
    have h := GraphBounds.row_bound (F.verts q) (F.out q) (F.selected q) F.D (F.bad q)
      F.L (F.hm q hq) (F.hrow q hq) (F.hsep q hq) (F.hrich q hq) (F.hbad q hq) (F.hcap q hq)
    calc
      (F.D * (F.selected q).card) ^ 2 = F.D * (F.D * (F.selected q).card ^ 2) := by ring
      _ ≤ F.D * (K * F.edgeCount q ^ 2) := Nat.mul_le_mul_left F.D
        (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (F.hsize q hq))))
      _ = F.D * F.edgeCount q * (K * F.edgeCount q) := by ring
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hD)
  calc
    F.D * (F.D * F.totalPaths ^ 2) = (∑ q ∈ F.denoms, F.D * (F.selected q).card) ^ 2 := by
      rw [← Finset.mul_sum, totalPaths]
      ring
    _ ≤ (∑ q ∈ F.denoms, F.D * F.edgeCount q) * ∑ q ∈ F.denoms, K * F.edgeCount q :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F.denoms
        (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) local_sq
    _ = F.D * (F.N * F.L ^ 2 * F.totalEdges ^ 2) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, totalEdges]
      unfold K
      ring

open EndpointPowers Filter

/-- One-sided power estimates at a fixed scale. Here edges is the exponent of
the ambient graph edge count and paths is a lower exponent for the selected
paths at this W. The two contributions to the row edge count are kept separate. -/
structure Estimates (p : Params) (z t edges paths Q δ : ℝ) : Prop where
  hP : Q ^ (paths - δ) ≤ (F.totalPaths : ℝ)
  hD : Q ^ (4 * p.a - z - δ) ≤ (F.D : ℝ)
  hN : (F.N : ℝ) ≤ Q ^ (t - p.g + δ)
  hL : (F.L : ℝ) ≤ Q ^ (4 * p.a - t + δ)
  hE : (F.totalEdges : ℝ) ≤ Q ^ (edges + δ) * (1 + Q ^ (2 * t - p.a - p.A))

variable {p : Params} {z t edges paths : ℝ}

/-- Compare powers in the squared estimate, absorbing the factor two in
the larger of the two edge contributions into one more Q^δ. -/
theorem exponent_bound {Q δ : ℝ} (hQ : 1 < Q) (hδ : 2 ≤ Q ^ δ)
    (h : F.Estimates p z t edges paths Q δ) :
    paths ≤ edges + (t - p.g) / 2 + (4 * p.a - t) -
      (4 * p.a - z) / 2 + max 0 (2 * t - p.a - p.A) + 5 * δ := by
  have hpos : 0 < Q := lt_trans zero_lt_one hQ
  let r := 2 * t - p.a - p.A
  have hE : (F.totalEdges : ℝ) ≤ Q ^ (edges + δ + (δ + max 0 r)) := by
    refine h.hE.trans ?_
    rw [Real.rpow_add hpos (edges + δ), Real.rpow_add hpos δ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      1 + Q ^ r ≤ Q ^ max 0 r + Q ^ max 0 r := add_le_add
        (Real.one_le_rpow hQ.le (le_max_left _ _))
        (Real.rpow_le_rpow_of_exponent_le hQ.le (le_max_right _ _))
      _ = 2 * Q ^ max 0 r := (two_mul _).symm
      _ ≤ Q ^ δ * Q ^ max 0 r := mul_le_mul_of_nonneg_right hδ (by positivity)
  have hs : (F.D : ℝ) * (F.totalPaths : ℝ) ^ 2 ≤
      (F.N : ℝ) * (F.L : ℝ) ^ 2 * (F.totalEdges : ℝ) ^ 2 := by
    exact_mod_cast F.sum_bound
  have hc : Q ^ (4 * p.a - z - δ) * (Q ^ (paths - δ)) ^ 2 ≤
      Q ^ (t - p.g + δ) * (Q ^ (4 * p.a - t + δ)) ^ 2 *
        (Q ^ (edges + δ + (δ + max 0 r))) ^ 2 := by
    refine le_trans ?_ (hs.trans ?_)
    · gcongr
      · exact h.hD
      · exact h.hP
    · gcongr
      · exact h.hN
      · exact h.hL
  have hl := Real.log_le_log (by positivity) hc
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at hl
  simp only [Real.log_pow, Real.log_rpow hpos, Nat.cast_ofNat] at hl
  apply le_of_mul_le_mul_right _ (Real.log_pos hQ)
  unfold r at hl
  linarith only [hl]

variable {α : Type*} {l : Filter α} [l.NeBot] {Q : α → ℝ} (rows : α → RowFamily ι V A)

/-- Along any sequence of scales tending to infinity, one-sided estimates
with arbitrarily small power losses imply exactly the hypothesis hR. -/
theorem limiting_bound (hQ : Tendsto Q l atTop)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, (rows i).Estimates p z t edges paths (Q i) δ) :
    paths ≤ edges + (t - p.g) / 2 + (4 * p.a - t) -
      (4 * p.a - z) / 2 + max 0 (2 * t - p.a - p.A) := by
  by_contra! hgt
  let δ := (paths - (edges + (t - p.g) / 2 + (4 * p.a - t) -
    (4 * p.a - z) / 2 + max 0 (2 * t - p.a - p.A))) / 6
  have hδ : 0 < δ := div_pos (sub_pos.mpr hgt) (by norm_num)
  have hlarge : ∀ᶠ i in l, 2 ≤ Q i ^ δ :=
    ((tendsto_rpow_atTop hδ).comp hQ).eventually (eventually_ge_atTop 2)
  obtain ⟨i, hi, hiQ, hiδ⟩ :=
    ((h δ hδ).and ((hQ.eventually (eventually_gt_atTop 1)).and hlarge)).exists
  have hu := (rows i).exponent_bound hiQ hiδ hi
  unfold δ at hu
  linarith only [hu, hgt]

/-- The endpoint contradiction now consumes the separate row estimates in
place of a postulated path upper exponent. -/
theorem no_excess {vertices : ℝ}
    (hV : vertices ≤ p.mStar) (hE : vertices + 2 * p.a - p.H ≤ edges)
    (hP : edges + 2 * p.a - p.H ≤ paths)
    (hD : paths ≤ 2 * vertices + (4 * p.a - z))
    (ht : 6 / 5 ≤ t) (htz : t ≤ z)
    (hQ : Tendsto Q l atTop)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, (rows i).Estimates p z t edges paths (Q i) δ)
    (hs : p.u + p.w < 1 / 20) : False :=
  p.no_excess hV hE hP hD ht htz (limiting_bound rows hQ h) hs

end RowFamily
end Goldbach19
