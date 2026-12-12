import Goldbach19.GoldbachTransfer
import Goldbach19.FourierTransfer
import Goldbach19.FourierScope
import Goldbach19.ExtendedModel
import Goldbach19.RankinTail
import Goldbach19.ModelError
import Goldbach19.FareyTransfer
import Goldbach19.EndpointPowers
import Goldbach19.PathArithmetic
import Goldbach19.GraphBounds
import Goldbach19.HeathBrown
import Goldbach19.RowFamily
import Goldbach19.RealScales
import Goldbach19.FiniteCells
import Goldbach19.ArcChoice
import Goldbach19.ArcPacking
import Goldbach19.WeightDecay
import Goldbach19.ModelExtension
import Goldbach19.TwoBounds
import Goldbach19.PrimeEnergy
import Goldbach19.ShortArcs
import Goldbach19.LocalEnergy
import Goldbach19.HighMinor
import Goldbach19.DampedArc
import Goldbach19.DampedKernel
import Goldbach19.DampedShift
import Goldbach19.DampedEnergy
import Goldbach19.DampedPrefix
import Goldbach19.DampedAbel
import Goldbach19.DampedShort
import Goldbach19.AllModels
import Goldbach19.Levels
import Goldbach19.GridCount
import Goldbach19.GridGeometry
import Goldbach19.ReducePhase
import Goldbach19.Cumulative
import Goldbach19.KernelPacking
import Goldbach19.ExponentialGrid
import Goldbach19.GridAbel
import Goldbach19.WeightedGrid
import Goldbach19.SampleGrid
import Goldbach19.FoldedGrid
import Goldbach19.Denominators
import Goldbach19.CriticalCount
import Goldbach19.FactorSupport
import Goldbach19.FactorTuples
import Goldbach19.GridParseval
import Goldbach19.DyadicBoxes
import Goldbach19.SignedBoxes
import Goldbach19.PieceSupport
import Goldbach19.SelectPiece
import Goldbach19.PieceCoefficients
import Goldbach19.GridMass
import Goldbach19.ProductLength
import Goldbach19.ProductCount
import Goldbach19.Multipliers
import Goldbach19.CapSum
import Goldbach19.FlatAbel
import Goldbach19.Rectangle
import Goldbach19.FlatAtom
import Goldbach19.FlatProduct
import Goldbach19.FlatLength
import Goldbach19.FlatCount
import Goldbach19.NarrowCount
import Goldbach19.FiveCount
import Goldbach19.FiveTheorem

/-! Matching conventions and interfaces for the dyadic Goldbach problem. -/

/-! Checks relating the notation of the original four modules to the stated inputs. -/
namespace CombinedAudit
open ArithmeticFunction GoldbachDensityTransfer Goldbach19

theorem positive_phase {n : ℕ} (hn : 0 < n) :
    HasSum (fun q : ℕ =>
      (((moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
        ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          Complex.exp (2 * Real.pi * Complex.I * n * (a : ℂ) / q))
      (singularSeries n : ℂ) := by
  simpa only [ramanujanMass, GoldbachDensity.rationalPhase, Complex.star_def,
    map_mul, map_div₀, map_pow, map_sum, map_intCast, map_natCast, map_neg,
    map_ofNat, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, neg_mul,
    mul_neg, neg_neg, div_pow] using (singularSeries_hasSum hn).star

theorem positive_summands (n : ℕ) :
    (∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) =
      mangoldtConvolution n := by
  unfold mangoldtConvolution
  apply Finset.sum_subset
  · intro k hk
    exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega)
  · intro k hk h
    have hk' := Finset.mem_range.mp hk
    have ne : ¬ (1 ≤ k ∧ k < n) := mt Finset.mem_Ico.mpr h
    rcases show k = 0 ∨ k = n by omega with rfl | rfl <;> simp

theorem paper_transfer {ε : ℝ} (hε : 0 < ε)
    (hMS : ∃ A : ℝ, ∃ N : ℕ, ∀ Y : ℕ, N ≤ Y →
      ∑ n ∈ Finset.Ioc Y (2 * Y),
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ A * (Y : ℝ) ^ (19 / 8 + ε)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε) := by
  apply exceptionalCount_of_meanSquare19_8 hε
  simpa only [positive_summands, sq_abs] using hMS

/-- The manuscript's full range of real scales, still conditional on the three
integer-scale estimates for the same cutoff and a choice of cells. -/
theorem paper_mean_square_of_three_moments {ψ : ℝ → ℝ} (hψ : ExtendedModel.Cutoff ψ)
    {ε : ℝ} (hε : 0 < ε) (h : ExtendedModel.MomentInput ψ ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε) := by
  simp only [positive_summands, sq_abs]
  exact RealScales.all_real _ (fun _ => sq_nonneg _) (by linarith)
    (ExtendedModel.mean_square_of_three_moments hψ hε h)

/-- All real scales and the actual prime-pair exceptional count from the same
three estimates for a specified measurable partition. The estimates are inputs. -/
theorem paper_bounds_of_arc_estimates {ψ : ℝ → ℝ} (hψ : ExtendedModel.Cutoff ψ)
    {ε : ℝ} (hε : 0 < ε) (h : ArcChoice.Bounds ψ ε) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε)) := by
  have hm := ArcChoice.momentInput_of_bounds hψ h
  exact ⟨paper_mean_square_of_three_moments hψ hε hm,
    ExtendedModel.exceptionalCount_of_three_moments hψ hε hm⟩

/-- With the paper's monotone cutoff, the model extension is proved
in Lean. Two estimates involving the prime sum remain as inputs. -/
theorem paper_bounds_of_two {ψ : ℝ → ℝ} (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) {ε : ℝ} (hε : 0 < ε) (h : ArcChoice.TwoBounds ψ ε) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε)) :=
  paper_bounds_of_arc_estimates hψ hε (ArcChoice.bounds_of_two hψ hm hε h)

/-- An alternative route through a pointwise estimate on short arcs
and the high-value fourth moment of the prime sum on the minor arcs.
Both analytic estimates remain hypotheses. -/
theorem paper_bounds_of_high {ψ : ℝ → ℝ} (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) {ε : ℝ} (hε : 0 < ε)
    (hs : ArcChoice.ShortError ψ) (hh : ArcChoice.HighFourth ψ ε) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε)) :=
  paper_bounds_of_two hψ hm hε (ArcChoice.two_of_short hψ hm hε
    (ArcChoice.fourth_of_high hψ hm hε hs hh) hs)

/-- With a continuously differentiable monotone cutoff and primitive Dirichlet
GRH, the remaining estimate is a single fourth moment for high values of
the prime sum away from all short arcs. This estimate is an explicit input. -/
theorem paper_bounds_of_grh_and_high {ψ : ℝ → ℝ}
    (hg : Goldbach19.DirichletGRH) (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) (hh : ArcChoice.HighFourth ψ ε) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε)) :=
  paper_bounds_of_high hψ hm hε (Damped.short_error hg hψ hreg) hh

/-- The remaining arithmetic input can instead be given as a bound on
finite blocks on every translate of a grid with 4X points. -/
theorem paper_bounds_of_grh_and_grid {ψ : ℝ → ℝ}
    (hg : Goldbach19.DirichletGRH) (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) (hgrid : ArcChoice.GridCount ψ (ε/2)) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε)) :=
  paper_bounds_of_grh_and_high hg hψ hm hreg hε (ArcChoice.high_of_grid hψ hm hε hgrid)

/-- It suffices to treat critical blocks. The folded estimate and
the elimination of noncritical blocks use primitive Dirichlet GRH. -/
theorem paper_bounds_of_grh_and_critical {ψ : ℝ → ℝ}
    (hg : Goldbach19.DirichletGRH) (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) (hcrit : ArcChoice.CriticalCount ψ (ε/2)) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε)) :=
  paper_bounds_of_grh_and_grid hg hψ hm hreg hε
    (ArcChoice.grid_of_critical hg hψ hreg (by positivity) hcrit)

/-- A remaining hypothesis on the long products selected from critical blocks.
It is equivalent to CriticalCount for this cutoff and positive loss. -/
theorem paper_bounds_of_grh_and_products {ψ : ℝ → ℝ}
    (hg : Goldbach19.DirichletGRH) (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) (hprod : Boxes.ProductCount ψ (ε/2)) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε)) :=
  paper_bounds_of_grh_and_critical hg hψ hm hreg hε
    (Boxes.critical_of_products hψ hm (by positivity) hprod)

/-- A consequence for errors of either sign, with no restriction to even n
or to integers having few representations. -/
theorem deviations_of_grh_and_products {ψ : ℝ → ℝ}
    (hg : Goldbach19.DirichletGRH) (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) (hprod : Boxes.ProductCount ψ (ε/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ H : ℝ, 0 < H →
      (((Finset.Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n =>
        H < |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n-k)) -
          (n:ℝ)*singularSeries n|)).card : ℝ) ≤ C * x^(19/8+ε) / H^2 := by
  obtain ⟨C,hC,h⟩ := (paper_bounds_of_grh_and_products hg hψ hm hreg hε hprod).1
  refine ⟨C,hC,?_⟩
  intro x hx H hH
  apply (le_div_iff₀ (by positivity : 0 < H^2)).mpr
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply le_trans _ (h x hx)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun n : ℕ => H < |(∑ k ∈ Finset.Ico 1 n,
      vonMangoldt k * vonMangoldt (n-k)) - (n:ℝ)*singularSeries n|) _)
    (fun _ _ _ => sq_nonneg _))
  apply Finset.sum_le_sum
  intro n hn
  exact pow_le_pow_left₀ hH.le (Finset.mem_filter.mp hn).2.le 2

/-- The count on the surviving products is still an explicit hypothesis. -/
theorem paper_bounds_of_grh_and_flat {ψ : ℝ → ℝ}
    (hg : Goldbach19.DirichletGRH) (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) (hflat : Boxes.FlatCount ψ (ε/2)) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε)) :=
  paper_bounds_of_grh_and_products hg hψ hm hreg hε
    ((Boxes.products_iff_flat hψ hm (by positivity)).mpr hflat)

/-- Two-sided deviations conditional on the same count and GRH. -/
theorem deviations_of_grh_and_flat {ψ : ℝ → ℝ}
    (hg : Goldbach19.DirichletGRH) (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) (hflat : Boxes.FlatCount ψ (ε/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ H : ℝ, 0 < H →
      (((Finset.Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n =>
        H < |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n-k)) -
          (n:ℝ)*singularSeries n|)).card : ℝ) ≤ C * x^(19/8+ε) / H^2 :=
  deviations_of_grh_and_products hg hψ hm hreg hε
    ((Boxes.products_iff_flat hψ hm (by positivity)).mpr hflat)

/-- The count on products with all widths below X^(1/4) is still an explicit hypothesis. -/
theorem paper_bounds_of_grh_and_narrow {ψ : ℝ → ℝ}
    (hg : Goldbach19.DirichletGRH) (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) (hnarrow : Boxes.NarrowCount ψ (ε/2)) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε)) :=
  paper_bounds_of_grh_and_flat hg hψ hm hreg hε
    ((Boxes.flat_iff_narrow hψ hm (by positivity)).mpr hnarrow)

/-- Two-sided deviations conditional on the same count and GRH. -/
theorem deviations_of_grh_and_narrow {ψ : ℝ → ℝ}
    (hg : Goldbach19.DirichletGRH) (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) (hnarrow : Boxes.NarrowCount ψ (ε/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ H : ℝ, 0 < H →
      (((Finset.Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n =>
        H < |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n-k)) -
          (n:ℝ)*singularSeries n|)).card : ℝ) ≤ C * x^(19/8+ε) / H^2 :=
  deviations_of_grh_and_flat hg hψ hm hreg hε
    ((Boxes.flat_iff_narrow hψ hm (by positivity)).mpr hnarrow)

/-- Interface isolating the five-factor estimate proved by `Boxes.five_count`. -/
theorem paper_bounds_of_grh_and_five {ψ : ℝ → ℝ}
    (hg : Goldbach19.DirichletGRH) (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) (hfive : Boxes.FiveCount ψ (ε/2)) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε)) :=
  paper_bounds_of_grh_and_narrow hg hψ hm hreg hε
    ((Boxes.narrow_iff_five hψ hm (by positivity)).mpr hfive)

/-- Two-sided deviations conditional on the same count and GRH. -/
theorem deviations_of_grh_and_five {ψ : ℝ → ℝ}
    (hg : Goldbach19.DirichletGRH) (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) (hfive : Boxes.FiveCount ψ (ε/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ H : ℝ, 0 < H →
      (((Finset.Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n =>
        H < |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n-k)) -
          (n:ℝ)*singularSeries n|)).card : ℝ) ≤ C * x^(19/8+ε) / H^2 :=
  deviations_of_grh_and_narrow hg hψ hm hreg hε
    ((Boxes.narrow_iff_five hψ hm (by positivity)).mpr hfive)

/-! ## The full implication with no auxiliary counting hypotheses -/

open scoped ContDiff

theorem fixed_cutoff : ∃ ψ : ℝ → ℝ, ExtendedModel.Cutoff ψ ∧
    AntitoneOn ψ (Set.Ici 0) ∧ ContDiffOn ℝ 1 ψ (Set.Icc 0 1) := by
  let ψ := fun x : ℝ => Real.smoothTransition (2-2*x)
  have h : ContDiff ℝ ∞ ψ := by
    apply Real.smoothTransition.contDiff.comp
    fun_prop
  refine ⟨ψ,⟨?_,?_⟩,?_,(h.of_le (by simp)).contDiffOn⟩
  · intro x _ hx
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · intro x hx
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · intro x _ y _ hxy
    exact Real.smoothTransition.monotone (by linarith)

/-- Primitive Dirichlet GRH implies the dyadic mean-square bound on all
real scales and the bound for the exceptional set of even integers. -/
theorem paper_bounds_of_grh (hg : Goldbach19.DirichletGRH) {ε : ℝ} (hε : 0 < ε) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε)) := by
  obtain ⟨ψ,hψ,hm,hreg⟩ := fixed_cutoff
  exact paper_bounds_of_grh_and_five hg hψ hm hreg hε (Boxes.five_count hψ hm (by positivity))

/-- Count deviations of either sign, with no restriction on parity. -/
theorem deviations_of_grh (hg : Goldbach19.DirichletGRH) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ H : ℝ, 0 < H →
      (((Finset.Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n =>
        H < |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n-k)) -
          (n:ℝ)*singularSeries n|)).card : ℝ) ≤ C * x^(19/8+ε) / H^2 := by
  obtain ⟨ψ,hψ,hm,hreg⟩ := fixed_cutoff
  exact deviations_of_grh_and_five hg hψ hm hreg hε (Boxes.five_count hψ hm (by positivity))

#print Goldbach19.DirichletGRH
#check Goldbach19.Boxes.five_count
#print axioms Goldbach19.Boxes.five_count
#check paper_bounds_of_grh
#print axioms paper_bounds_of_grh
#check deviations_of_grh
#print axioms deviations_of_grh

open Goldbach19.GraphBounds

theorem primitive_for_row {V : Type*} (p : Path V ℕ) (hp : Separated p)
    (hs : p.s.Prime) (ht : p.t.Prime) (hl : p.l.Prime) (hf : p.f.Prime) :
    IsCoprime ((p.s : ℤ) * p.l) ((p.t : ℤ) * p.f) :=
  PathArithmetic.primitive_of_primes hs hl ht hf hp.1 hp.2.2.1 hp.2.2.2 hp.2.1

theorem boundary_exponents_exist :
    ∃ p : Goldbach19.EndpointPowers.Params, p.fourth = 19 / 4 ∧
      p.row (3 / 2) (3 / 2) = 0 ∧ p.zStar = 3 / 2 := by
  let p : Goldbach19.EndpointPowers.Params :=
    ⟨1/20, 0, 0, 1/20, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
     by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
     by norm_num, by norm_num⟩
  have h : p.Boundary (3/2) (3/2) := by
    norm_num [Goldbach19.EndpointPowers.Params.Boundary, p]
  obtain ⟨_, _, _, _, hz, _, _, hf⟩ := p.boundary_scales h
  exact ⟨p, hf, (p.equality_iff (by norm_num) le_rfl hz.ge).mpr h, hz⟩

#check positive_phase
#print axioms positive_phase
#check positive_summands
#print axioms positive_summands
#check paper_transfer
#print axioms paper_transfer
#check primitive_for_row
#print axioms primitive_for_row
#check boundary_exponents_exist
#print axioms boundary_exponents_exist
end CombinedAudit
