import Goldbach19.FareyTransfer

/-!
# Integrability on a finite measurable partition

Every cell has a fixed rational label. Neither the size of a cell nor
its geometry enters this step. The estimates for the three integrals
are separate analytic questions.
-/

namespace Goldbach19.ExtendedModel

open AddCircle ArithmeticFunction MeasureTheory GoldbachDensityCircle

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Finite measurable patching on the circle. -/
theorem memLp_select {ι : Type*} (labels : Finset ι) (pick : AddCircle (1 : ℝ) → ι)
    (hm : ∀ t, pick t ∈ labels)
    (hs : ∀ i ∈ labels, MeasurableSet {t | pick t = i})
    (f : ι → AddCircle (1 : ℝ) → ℂ) (hc : ∀ i, Continuous (f i)) :
    MemLp (fun t => f (pick t) t) 2 haarAddCircle := by
  classical
  let g := fun i => Set.indicator {t | pick t = i} (f i)
  have he : (fun t => f (pick t) t) = fun t => ∑ i ∈ labels, g i t := by
    funext t
    rw [Finset.sum_eq_single_of_mem (pick t) (hm t)]
    · simp [g]
    · intro i _ h
      exact Set.indicator_of_notMem (show t ∉ {x | pick x = i} from Ne.symm h) _
  rw [he]
  apply memLp_finsetSum labels (f := g)
  intro i hi
  exact ((hc i).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator
    (hs i hi).nullMeasurableSet

theorem model_continuous {X : ℕ} {w : ℕ → ℂ} (hw : Flat X w) (P : ℕ) :
    Continuous (model w P) := by
  have hc (q a : ℕ) : Continuous (translate w q a) :=
    continuous_const.mul (((series_continuous hw.summable).pow 2).comp
      (continuous_id.sub continuous_const))
  have he : model w P = fun t => ∑ q ∈ Finset.range (P + 1),
      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), translate w q a t := by
    funext t
    simp only [model, block, Finset.sum_apply]
  rw [he]
  exact continuous_finsetSum _ (fun q _ => continuous_finsetSum _ (fun a _ => hc q a))

/-- At a positive scale, the three integrability conditions hold for
every finite measurable choice of rational labels. -/
theorem cell_integrability {X : ℕ} {ψ : ℝ → ℝ} (hψ : Cutoff ψ) (hX : 0 < X)
    (labels : Finset (ℕ × ℕ)) (pick : AddCircle (1 : ℝ) → ℕ × ℕ)
    (hm : ∀ t, pick t ∈ labels) (hs : ∀ i ∈ labels, MeasurableSet {t | pick t = i}) :
    let D := discrepancy ψ X pick
    let M := localModel ψ X pick
    let G := model (weights ψ X) (order X)
    MemLp (fun t => D t ^ 2) 2 haarAddCircle ∧
    MemLp (fun t => M t * D t) 2 haarAddCircle ∧
    MemLp (fun t => M t ^ 2 - G t) 2 haarAddCircle := by
  let S := positiveFrequencySeries (primeWeights ψ X)
  let L := fun (i : ℕ × ℕ) => localModel ψ X (fun _ => i)
  let G := model (weights ψ X) (order X)
  have hw := weights_flat hψ hX
  have hS : Continuous S := series_continuous (primeWeights_summable hψ hX)
  have hL (i) : Continuous (L i) :=
    continuous_const.mul ((series_continuous hw.summable).comp
      (continuous_id.sub continuous_const))
  have hG : Continuous G := model_continuous hw _
  refine ⟨?_, ?_, ?_⟩
  · exact memLp_select labels pick hm hs (fun i t => (S t - L i t) ^ 2)
      (fun i => (hS.sub (hL i)).pow 2)
  · exact memLp_select labels pick hm hs (fun i t => L i t * (S t - L i t))
      (fun i => (hL i).mul (hS.sub (hL i)))
  · exact memLp_select labels pick hm hs (fun i t => L i t ^ 2 - G t)
      (fun i => ((hL i).pow 2).sub hG)

end Goldbach19.ExtendedModel
