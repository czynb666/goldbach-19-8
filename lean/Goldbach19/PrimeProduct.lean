import Goldbach19.PrimeSlice
import Goldbach19.FlatAtom
import Goldbach19.ProductCount

/-! # A common dyadic slice for the original signed product

The observation phases are already included in `testWeight`. Both the
factor left over from the split and the other atoms are retained. -/

namespace Goldbach19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset PrimeCut

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j K : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j}

def atomBand (A : ℕ) := Ico A (2*A)

noncomputable def atomContribution (s : Shape (4*X) j) (i : Part j) (w : ℕ → ℂ) (k : ℕ) :
    ℂ := ∑ m ∈ Icc 1 (4*X), (rest s i m:ℂ) * ((atom (4*X) j i k:ℂ) * w (k*m))

theorem atom_sum (hψ : Cutoff ψ) (hx : 0 < X) (t : AddCircle (1:ℝ))
    (J : Finset ℕ) (s : Shape (4*X) j) (i : Part j) :
    evaluate (4*X) (testWeight ψ X t J) (piece (4*X) j s) =
      ∑ k ∈ atomBand (width s i), atomContribution s i (testWeight ψ X t J) k := by
  have hz (n : ℕ) (h : 4*X ≤ n) : testWeight ψ X t J n = 0 := by
    have h' : 4*(X:ℝ) ≤ n := by exact_mod_cast h
    simp [testWeight, weights, hψ.zero _ ((one_le_div (by positivity : 0 < 4*(X:ℝ))).mpr h')]
  rw [evaluate,split_piece s i]
  apply (rectangle _ _ (width_pos s i) _ (rest s i) _ hz (fun k h =>
    ⟨(band_mem h).1,(band_mem h).2.1⟩)).trans
  unfold atomContribution atomBand
  rw [sum_comm (s:=Ico (width s i) (2*width s i))]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun k hk => by rw [band_value _ hk]

noncomputable def slicePairing (ψ : ℝ → ℝ) (X : ℕ) (t : AddCircle (1:ℝ)) (J : Finset ℕ)
    (s : Shape (4*X) j) (i : Part j) (K : ℕ) (c : Bool × ℕ) : ℂ :=
  ∑ z ∈ slice K (atomBand (width s i)) c,
    atomContribution s i (testWeight ψ X t J) (shortPart z * longPart z)

set_option maxRecDepth 4096 in
theorem product_slice (hψ : Cutoff ψ) (hx : 0 < X)
    (hb : ProductBlock ψ X δ t J V P j s) (i : Part j)
    (hk : 1 < K) (ha : K^2 < width s i) (hy : 2*width s i ≤ 4*X) :
    ∃ c : Bool × ℕ, c.2 < depth (4*X) ∧ (slice K (atomBand (width s i)) c).Nonempty ∧
      (J.card:ℝ)*V ≤ 2*(depth (4*X):ℝ)*loss (4*X)*‖slicePairing ψ X t J s i K c‖ := by
  have hu : ∀ m ∈ atomBand (width s i), K^2 < m ∧ m ≤ 4*X := by
    intro m hm
    obtain ⟨h1,h2⟩ := mem_Ico.mp hm
    exact ⟨ha.trans_le h1,h2.le.trans hy⟩
  have hp := hb.large
  rw [Large,atom_sum hψ hx t J s i] at hp
  have hn : 0 < (J.card:ℝ) := lt_trans (by positivity) hb.critical.2.1
  have hv := hb.block.2.1
  have h := (mul_pos hn hv).trans_le hp
  have hl := loss_pos (4*X)
  have hpos : 0 < ‖∑ m ∈ atomBand (width s i),
      atomContribution s i (testWeight ψ X t J) m‖ :=
    pos_of_mul_pos_right h hl.le
  obtain ⟨c,hc,he,hm⟩ := select_slice hk hu _ hpos
  refine ⟨c,hc,he,?_⟩
  apply hp.trans
  apply (mul_le_mul_of_nonneg_left hm hl.le).trans_eq
  simp only [slicePairing,recover]
  ring

end Goldbach19.Boxes
