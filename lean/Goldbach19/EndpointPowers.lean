import Mathlib

/-!
# Limiting exponents for the five-prime argument

Every variable below is a real exponent to a common base. In particular z and t
are the exponents of Z and W. The graph, lattice and analytic estimates are
inputs at the level of exponents. No existence assertion for dyads is made.

The principal results are `Params.strict_tests`, `Params.row_bound`,
`Params.no_excess` and `Params.equality_iff`.
-/

noncomputable section
namespace Goldbach19.EndpointPowers

set_option maxHeartbeats 800000

/-- The closed parameter region after selecting the incidence and label dyads. -/
structure Params where
  u : ℝ
  w : ℝ
  d : ℝ
  σ : ℝ
  e₀ : ℝ
  π₀ : ℝ
  ξ : ℝ
  hu : 0 ≤ u
  hw : 0 ≤ w
  budget : u + w ≤ 1 / 20
  dlo : -(4 * w) / 3 ≤ d
  dhi : d ≤ 0
  slo : 0 ≤ σ
  shi : σ ≤ u
  elo : 0 ≤ e₀
  ehi : e₀ ≤ u - π₀
  plo : 0 ≤ π₀
  phi : π₀ ≤ σ
  xlo : 0 ≤ ξ

namespace Params

variable (p : Params)

def v : ℝ := (p.w + 1 / 5) / 2
def ν : ℝ := 6 / 5 + p.w
def g : ℝ := 4 / 5 - p.w
def a : ℝ := 2 / 5 + p.d
def b : ℝ := 2 - p.a
def A : ℝ := p.b + 2 * p.a
def n : ℝ := p.ν - 2 * p.σ - p.e₀
def r₀ : ℝ := p.u - p.e₀
def nStar : ℝ := p.ν - 2 * p.u + p.e₀
def lam : ℝ := max 0 (2 * p.d + p.w - 2 * p.σ)
def mStar : ℝ := p.nStar + 2 * p.π₀ + p.ξ
def H : ℝ := 2 * p.r₀ + 2 * p.σ - 3 * p.π₀ - p.ξ + p.lam
def zStar : ℝ := p.mStar + 2 * p.H
def gap : ℝ := 1 / 20 - p.u - p.w
def fourth : ℝ := p.ν - p.u - 2 + 4 * (3 / 2 - p.v)

/-- Both normalizations of the fourth moment give the same excess. -/
theorem fourth_eq : p.fourth = 24 / 5 - p.u - p.w ∧
    p.fourth = 19 / 4 + p.gap ∧ p.fourth / 2 = 19 / 8 + p.gap / 2 := by
  unfold fourth ν v gap
  exact ⟨by ring, by ring, by ring⟩

theorem scales :
    p.ν = 1 + 2 * p.v ∧ p.g = 1 - 2 * p.v ∧
    1 / 3 ≤ p.a ∧ p.a ≤ 2 / 5 ∧ 8 / 5 ≤ p.b ∧ 7 / 3 ≤ p.A := by
  simp only [ν, g, v, A, b, a]
  refine ⟨by ring, by ring, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [p.dlo, p.dhi, p.hu, p.budget]

/-- The direct argument only needs r ≥ 1-u for the lower bound on the minimum. -/
theorem sample_tests {r : ℝ} (hr : 1 - p.u ≤ r) (hr' : r ≤ 1) :
    2 * p.a < r ∧ p.b < 2 * r ∧ 2 * (r - p.a) < p.b ∧
    p.v < p.a / 2 ∧ 2 - r < 3 / 2 - p.v ∧
    1 / 12 ≤ p.a - 2 * p.v - 2 * p.u ∧ p.ν - p.u ≤ p.b := by
  simp only [ν, v, b, a]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [p.dlo, p.dhi, p.hu, p.hw, p.budget, hr, hr']

theorem lam_bounds : 0 ≤ p.lam ∧ p.lam ≤ p.w := by
  unfold lam
  exact ⟨le_max_left _ _, max_le p.hw (by linarith only [p.dhi, p.slo])⟩

/-- The two costs in the restricted Fejer sum and the positive-part loss. -/
theorem fejer_tests :
    p.lam = max 0 (p.ν - 2 * p.σ + p.a - p.b) ∧
    p.n + p.a - p.b - p.π₀ ≤ p.lam ∧
    p.σ < p.a - p.r₀ + p.π₀ ∧
    p.σ < p.a - 2 * p.r₀ + 2 * p.π₀ + p.ξ - p.lam := by
  have hf : p.ν - 2 * p.σ + p.a - p.b = 2 * p.d + p.w - 2 * p.σ := by
    unfold ν b a
    ring
  have hl : 2 * p.d + p.w - 2 * p.σ ≤ p.lam := le_max_right _ _
  refine ⟨congrArg (max (0 : ℝ)) hf.symm, ?_, ?_, ?_⟩
  · unfold n
    linarith only [hf, hl, p.elo, p.plo]
  · unfold r₀
    linarith only [p.scales.2.2.1, p.elo, p.plo, p.shi, p.budget, p.hw]
  · unfold r₀
    linarith only [p.scales.2.2.1, p.elo, p.plo, p.shi, p.budget, p.hw,
      p.xlo, p.lam_bounds.2]

/-- I, the walk count, the count paired on the second cell, the transposed
edge count and its quotient by the total vertex bound, respectively. -/
theorem transposition :
    p.ν - p.u + p.a - p.σ = p.n + p.a + p.σ - p.r₀ ∧
    2 * (p.ν - p.u + p.a - p.σ) - (p.ν - p.u) = p.n + 2 * p.a - p.r₀ ∧
    2 * (p.n + 2 * p.a - p.r₀) - (p.a - p.π₀ + p.n) =
      p.n + 3 * p.a - 2 * p.r₀ + p.π₀ ∧
    2 * (p.n + 3 * p.a - 2 * p.r₀ + p.π₀) -
      (p.n + 2 * p.a - p.π₀ - p.ξ + p.lam) =
      p.n + 4 * p.a - 4 * p.r₀ + 3 * p.π₀ + p.ξ - p.lam ∧
    (p.n + 4 * p.a - 4 * p.r₀ + 3 * p.π₀ + p.ξ - p.lam) -
      (p.nStar + 2 * p.a) = 2 * p.a - p.H := by
  simp only [H, nStar, n, r₀]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

theorem H_bounds : p.H ≤ 4 * p.u + p.w ∧ 4 * p.u + p.w ≤ 1 / 5 - 3 * p.w := by
  unfold H r₀
  constructor
  · linarith only [p.elo, p.plo, p.xlo, p.shi, p.lam_bounds.2]
  · linarith only [p.budget]

theorem zStar_eq :
    p.zStar = p.ν + 2 * p.u + 4 * p.σ - 3 * p.e₀ - 4 * p.π₀ - p.ξ + 2 * p.lam := by
  unfold zStar mStar nStar H r₀
  ring

theorem z_bounds :
    p.zStar ≤ 6 / 5 + 6 * p.u + 3 * p.w ∧
    p.zStar ≤ 3 / 2 - 3 * p.w ∧ p.zStar ≤ 3 / 2 := by
  have h := p.zStar_eq
  unfold ν at h
  have h₁ : p.zStar ≤ 6 / 5 + 6 * p.u + 3 * p.w := by
    linarith only [h, p.elo, p.plo, p.xlo, p.shi, p.lam_bounds.2]
  exact ⟨h₁, by linarith only [h₁, p.budget], by linarith only [h₁, p.budget, p.hw]⟩

/-- A positive Fejer loss cancels the term 4d in the comparison with 4a. -/
theorem plane_gaps : p.zStar ≤ 4 * p.a - 1 / 12 ∧ p.zStar ≤ p.b - 1 / 10 := by
  constructor
  · have h := p.zStar_eq
    unfold ν lam at h
    unfold a
    rcases le_total (2 * p.d + p.w - 2 * p.σ) 0 with h₀ | h₁
    · rw [max_eq_left h₀] at h
      linarith only [h, p.elo, p.plo, p.xlo, p.dlo, p.shi, p.budget, p.hu]
    · rw [max_eq_right h₁] at h
      linarith only [h, p.elo, p.plo, p.xlo, p.budget, p.hu]
  · linarith only [p.z_bounds.2.2, p.scales.2.2.2.2.1]

/-- The upper bound for z follows from the two path lower bounds and the
capacity of the selected endpoint pairs. D₁ has exponent 4a-z. -/
theorem rich_pairs {vertices edges paths z : ℝ}
    (hV : vertices ≤ p.mStar) (hE : vertices + 2 * p.a - p.H ≤ edges)
    (hP : edges + 2 * p.a - p.H ≤ paths)
    (hD : paths ≤ 2 * vertices + (4 * p.a - z)) :
    z ≤ p.zStar ∧ 1 / 12 ≤ 4 * p.a - z ∧
    (6 * p.a - p.A) + 1 / 10 ≤ 4 * p.a - z := by
  have hz : z ≤ p.zStar := by
    unfold zStar
    linarith only [hV, hE, hP, hD]
  refine ⟨hz, by linarith only [hz, p.plane_gaps.1], ?_⟩
  unfold A
  linarith only [hz, p.plane_gaps.2]

theorem shift_bounds :
    p.zStar - p.a ≤ 4 / 5 + 6 * p.u + 13 * p.w / 3 ∧
    p.zStar - p.a ≤ 11 / 10 ∧
    p.zStar - 2 * p.a ≤ 2 / 5 + 6 * p.u + 17 * p.w / 3 ∧
    p.zStar - 2 * p.a ≤ 7 / 10 := by
  unfold a
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [p.z_bounds.1, p.dlo, p.budget, p.hw]

/-- Area and rank-one contributions to the unreduced denominator count. -/
theorem denominator_bounds {r : ℝ} (hr : 1 - p.u ≤ r) :
    2 * p.zStar - p.A ≤ 3 / 5 - 6 * p.w - p.d ∧
    3 / 5 - 6 * p.w - p.d ≤ 3 / 5 ∧ p.zStar - r ≤ 11 / 20 ∧
    max (2 * p.zStar - p.A) (p.zStar - r) ≤ 3 / 5 := by
  have h₁ : 2 * p.zStar - p.A ≤ 3 / 5 - 6 * p.w - p.d := by
    unfold A b a
    linarith only [p.z_bounds.2.1]
  have h₂ : 3 / 5 - 6 * p.w - p.d ≤ 3 / 5 := by
    linarith only [p.hw, p.dlo]
  have h₃ : p.zStar - r ≤ 11 / 20 := by
    linarith only [hr, p.budget, p.hw, p.z_bounds.2.2]
  exact ⟨h₁, h₂, h₃, max_le (h₁.trans h₂) (by linarith only [h₃])⟩

/-- Both deletions have strict slack even on the closed budget. -/
theorem deletion_bounds :
    max 0 (2 * (6 / 5) - p.A) = -p.d ∧
    2 * p.H + 3 / 5 - p.g - p.a ≤ -1 / 5 - 11 * p.w / 3 ∧
    2 * p.H - p.d - p.g ≤ -2 / 5 - 11 * p.w / 3 := by
  simp only [A, b, a, g]
  refine ⟨?_, ?_, ?_⟩
  · rw [max_eq_right (by linarith only [p.dhi])]
    ring
  · linarith only [p.H_bounds.1, p.H_bounds.2, p.dlo]
  · linarith only [p.H_bounds.1, p.H_bounds.2, p.dlo]

/-- At W ≥ R^(6/5), sharing a label on the same side is negligible. -/
theorem label_gap {z t : ℝ} (ht : 6 / 5 ≤ t) (hz : z ≤ p.zStar) :
    z - t - p.a ≤ -1 / 30 ∧
    max 0 (4 * p.a - t - p.a) ≤ (4 * p.a - z) - 1 / 30 := by
  have h : z - t - p.a ≤ -1 / 30 := by
    linarith only [p.scales.2.2.1, p.z_bounds.2.2, ht, hz]
  exact ⟨h, max_le (by linarith only [p.plane_gaps.1, hz]) (by linarith only [h])⟩

/-! ## The last two row exponents, relative to E_G times the minimum degree -/

def sharp : ℝ := p.H - p.g / 2 + 2 * p.zStar - 3 * p.a - p.b
def rankOne (z t : ℝ) : ℝ := p.H - p.g / 2 + (z - t) / 2
def rankTwo (z t : ℝ) : ℝ := p.rankOne z t + (2 * t - p.a - p.A)
def row (z t : ℝ) : ℝ := max (p.rankOne z t) (p.rankTwo z t)

theorem sharp_eq :
    p.sharp = -4 / 5 + 6 * p.u + 10 * p.σ - 8 * p.e₀ - 11 * p.π₀ - 3 * p.ξ +
      5 * p.lam + (5 / 2) * p.w - 2 * p.d := by
  unfold sharp
  rw [p.zStar_eq]
  unfold H r₀ ν g b a
  ring

/-- Keep the losses separately to identify all the boundary parameters. -/
theorem sharp_loss :
    p.sharp ≤ -16 * p.gap - (35 / 6) * p.w - 10 * (p.u - p.σ) -
      8 * p.e₀ - 11 * p.π₀ - 3 * p.ξ := by
  unfold gap
  linarith only [p.sharp_eq, p.dlo, p.lam_bounds.2]

theorem sharp_bound :
    p.sharp ≤ -4 / 5 + 16 * p.u + (61 / 6) * p.w ∧
    p.sharp ≤ -16 * p.gap := by
  have h := p.sharp_loss
  unfold gap at h ⊢
  constructor <;> linarith only [h, p.shi, p.elo, p.plo, p.xlo, p.hw]

/-- All six comparisons used for the original strict-budget proof. Use r = 1-κ
for an intrinsic minimum or the physical denominator exponent for the direct proof. -/
theorem strict_tests {r : ℝ} (hr : 1 - p.u ≤ r) (hs : p.u + p.w < 1 / 20) :
    p.H + p.σ < p.a ∧ p.zStar < min (4 * p.a) p.b ∧ 2 * p.H + p.a < p.g ∧
    p.zStar - p.a < p.A / 2 ∧ p.zStar - 2 * p.a < r ∧
    p.H + 2 * p.zStar - 3 * p.a - p.b < p.g / 2 := by
  obtain ⟨_, _, ha, ha', _, hA⟩ := p.scales
  refine ⟨?_, lt_min ?_ ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [ha, p.H_bounds.1, p.shi, hs, p.hw]
  · linarith only [p.plane_gaps.1]
  · linarith only [p.plane_gaps.2]
  · unfold g
    linarith only [p.H_bounds.1, ha', hs, p.hw]
  · linarith only [p.shift_bounds.2.1, hA]
  · linarith only [p.shift_bounds.2.2.2, hr, hs, p.hw]
  · have h := p.sharp_bound.2
    unfold sharp gap at h
    linarith only [h, hs]

/-- Logarithmic form of the bound after summing row edges. The first term is
from sqrt(n_q), the second from L_*, the third from the reciprocal sqrt(D₁). -/
theorem row_formula (z t : ℝ) :
    (t - p.g) / 2 + (4 * p.a - t) - (4 * p.a - z) / 2 +
      max 0 (2 * t - p.a - p.A) - (2 * p.a - p.H) = p.row z t := by
  unfold row rankTwo
  rcases le_total 0 (2 * t - p.a - p.A) with h | h
  · have h' : p.rankOne z t ≤ p.rankOne z t + (2 * t - p.a - p.A) := by
      linarith only [h]
    rw [max_eq_right h, max_eq_right h']
    unfold rankOne
    ring
  · have h' : p.rankOne z t + (2 * t - p.a - p.A) ≤ p.rankOne z t := by
      linarith only [h]
    rw [max_eq_left h, max_eq_left h']
    unfold rankOne
    ring

theorem rankOne_bound {z t : ℝ} (ht : 6 / 5 ≤ t) (hz : z ≤ p.zStar) :
    p.rankOne z t ≤ -1 / 20 := by
  unfold rankOne g
  linarith only [p.H_bounds.1, p.H_bounds.2, p.z_bounds.2.2, p.hw, ht, hz]

theorem rankTwo_eq (z t : ℝ) :
    p.rankTwo z t = p.sharp - 2 * (p.zStar - z) - (3 / 2) * (z - t) := by
  unfold rankTwo rankOne sharp A
  ring

/-- Uniform quantitative saving. Only the rank-two term can be sharp. -/
theorem row_bound {z t : ℝ} (ht : 6 / 5 ≤ t) (htz : t ≤ z) (hz : z ≤ p.zStar) :
    p.row z t ≤ -min (1 / 20) (16 * p.gap) := by
  apply max_le
  · linarith only [p.rankOne_bound ht hz, min_le_left (1 / 20 : ℝ) (16 * p.gap)]
  · linarith only [p.rankTwo_eq z t, p.sharp_bound.2, htz, hz,
      min_le_right (1 / 20 : ℝ) (16 * p.gap)]

theorem row_strict {z t : ℝ} (ht : 6 / 5 ≤ t) (htz : t ≤ z) (hz : z ≤ p.zStar)
    (hs : p.u + p.w < 1 / 20) : p.row z t < 0 := by
  have h : 0 < min (1 / 20) (16 * p.gap) := by
    unfold gap
    exact lt_min (by norm_num) (by linarith only [hs])
  linarith only [p.row_bound ht htz hz, h]

/-- A putative excess gives incompatible lower and upper exponents for
the same collection of paths. The row upper bound retains the two ranks. -/
theorem no_excess {vertices edges paths z t : ℝ}
    (hV : vertices ≤ p.mStar) (hE : vertices + 2 * p.a - p.H ≤ edges)
    (hP : edges + 2 * p.a - p.H ≤ paths)
    (hD : paths ≤ 2 * vertices + (4 * p.a - z))
    (ht : 6 / 5 ≤ t) (htz : t ≤ z)
    (hR : paths ≤ edges + (t - p.g) / 2 + (4 * p.a - t) -
      (4 * p.a - z) / 2 + max 0 (2 * t - p.a - p.A))
    (hs : p.u + p.w < 1 / 20) : False := by
  have hz := (p.rich_pairs hV hE hP hD).1
  linarith only [p.row_formula z t, p.row_strict ht htz hz hs, hR, hP]

/-- A numerical inequality for limiting exponents only. The parameters and row
comparisons are inputs. This result does not bound an integral or a sum. -/
theorem fourth_bound {z t : ℝ} (ht : 6 / 5 ≤ t) (htz : t ≤ z) (hz : z ≤ p.zStar)
    (hR : 0 ≤ p.row z t) :
    p.fourth ≤ 19 / 4 ∧ p.fourth / 2 ≤ 19 / 8 := by
  have hs : 1 / 20 ≤ p.u + p.w :=
    le_of_not_gt fun h => (not_lt_of_ge hR) (p.row_strict ht htz hz h)
  constructor <;> linarith only [hs, p.fourth_eq.1]

/-! ## Equality on the closed region -/

/-- The only possible equality of the row exponents. -/
def Boundary (z t : ℝ) : Prop :=
  p.u = 1 / 20 ∧ p.σ = 1 / 20 ∧ p.w = 0 ∧ p.d = 0 ∧ p.e₀ = 0 ∧
  p.π₀ = 0 ∧ p.ξ = 0 ∧ z = 3 / 2 ∧ t = 3 / 2

theorem boundary_of_nonneg {z t : ℝ} (ht : 6 / 5 ≤ t) (htz : t ≤ z) (hz : z ≤ p.zStar)
    (hR : 0 ≤ p.row z t) : p.Boundary z t := by
  have h₂ : 0 ≤ p.rankTwo z t := by
    by_contra h
    apply (not_lt_of_ge hR)
    exact max_lt (by linarith only [p.rankOne_bound ht hz]) (lt_of_not_ge h)
  have h₀ : 0 ≤ p.gap := by
    unfold gap
    linarith only [p.budget]
  have hsum : 16 * p.gap + (35 / 6) * p.w + 10 * (p.u - p.σ) + 8 * p.e₀ +
      11 * p.π₀ + 3 * p.ξ + 2 * (p.zStar - z) + (3 / 2) * (z - t) ≤ 0 := by
    linarith only [h₂, p.rankTwo_eq z t, p.sharp_loss]
  have hvan : p.gap = 0 ∧ p.w = 0 ∧ p.u = p.σ ∧ p.e₀ = 0 ∧
      p.π₀ = 0 ∧ p.ξ = 0 ∧ p.zStar = z ∧ z = t := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [hsum, h₀, p.hw, p.shi, p.elo, p.plo, p.xlo, hz, htz]
  obtain ⟨hgap, hw, hus, he, hp, hx, hzz, hzt⟩ := hvan
  unfold gap at hgap
  have hu : p.u = 1 / 20 := by linarith only [hgap, hw]
  have hs : p.σ = 1 / 20 := by linarith only [hus, hu]
  have hd : p.d = 0 := by linarith only [hw, p.dlo, p.dhi]
  have hl : p.lam = 0 := by linarith only [hw, p.lam_bounds.1, p.lam_bounds.2]
  have hz' := p.zStar_eq
  unfold ν at hz'
  have hZ : z = 3 / 2 := by linarith only [hz', hzz, hu, hw, hs, he, hp, hx, hl]
  exact ⟨hu, hs, hw, hd, he, hp, hx, hZ, hzt.symm.trans hZ⟩

theorem equality_iff {z t : ℝ} (ht : 6 / 5 ≤ t) (htz : t ≤ z) (hz : z ≤ p.zStar) :
    p.row z t = 0 ↔ p.Boundary z t := by
  constructor
  · intro hR
    exact p.boundary_of_nonneg ht htz hz (le_of_eq hR.symm)
  · rintro ⟨hu, hs, hw, hd, he, hp, hx, hZ, hT⟩
    have hl : p.lam = 0 := by linarith only [hw, p.lam_bounds.1, p.lam_bounds.2]
    norm_num [row, rankTwo, rankOne, A, b, a, g, H, r₀, max_def, hl,
      hu, hs, hw, hd, he, hp, hx, hZ, hT]

theorem boundary_scales {z t : ℝ} (h : p.Boundary z t) :
    p.v = 1 / 10 ∧ p.a = 2 / 5 ∧ p.H = 1 / 5 ∧ p.mStar = 11 / 10 ∧
    p.zStar = 3 / 2 ∧ 4 * p.a - z = 1 / 10 ∧ t - p.g = 7 / 10 ∧
    p.fourth = 19 / 4 := by
  obtain ⟨hu, hs, hw, hd, he, hp, hx, hZ, hT⟩ := h
  have hl : p.lam = 0 := by linarith only [hw, p.lam_bounds.1, p.lam_bounds.2]
  norm_num [v, a, zStar, mStar, nStar, H, r₀, ν, g, fourth, hl,
    hu, hs, hw, hd, he, hp, hx, hZ, hT]

/-- Both σ ≤ u-2κ and σ ≤ u-(1-r) force the corresponding loss to vanish. -/
theorem minimum_loss_zero {z t loss : ℝ} (h : p.Boundary z t) (h₀ : 0 ≤ loss)
    (hs : p.σ ≤ p.u - loss) : loss = 0 := by
  linarith only [h.1, h.2.1, h₀, hs]

theorem graph_at_equality {z t vertices edges paths : ℝ} (h : p.Boundary z t)
    (hV : vertices ≤ p.mStar) (hE : vertices + 2 * p.a - p.H ≤ edges)
    (hP : edges + 2 * p.a - p.H ≤ paths)
    (hD : paths ≤ 2 * vertices + (4 * p.a - z)) :
    vertices = 11 / 10 ∧ edges = 17 / 10 ∧ paths = 23 / 10 := by
  obtain ⟨_, ha, hH, hm, _, hD₁, _, _⟩ := p.boundary_scales h
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [ha, hH, hm, hD₁, hV, hE, hP, hD]

end Params
end Goldbach19.EndpointPowers
end

#print axioms Goldbach19.EndpointPowers.Params.strict_tests
#print axioms Goldbach19.EndpointPowers.Params.no_excess
#print axioms Goldbach19.EndpointPowers.Params.fourth_bound
#print axioms Goldbach19.EndpointPowers.Params.equality_iff
