import Goldbach19.ActualCount
import Goldbach19.ActualEdge
import Goldbach19.ActualHeight
import Goldbach19.RichLiftHeight
import Goldbach19.RichModel

/-! # A rich system on the selected contact graph of the actual samples -/

namespace Goldbach19.Actual

open Finset RichLift LiftGraph
open scoped Classical

variable {X S M : ℕ} {ψ : ℝ → ℝ} {δ V P B K F G : ℝ} {t : AddCircle (1 : ℝ)}
  {J : Finset ℕ} {I : Finset (ℕ × ℕ)} {st : ℕ × ℕ} {R : Finset ContactPath}

/-- The two projections, the lower height, the edge offsets and the folded
count all use the very same translated sample and the same CRT lift. -/
theorem realize (hx : 0 < X) (hb : ArcChoice.Block ψ X δ t J V P)
    (hc : ArcChoice.Critical X δ t J V P) (hI : I ⊆ Sample.table J S)
    (hs : Scales (S : ℝ) B (4 * (X : ℝ))) (hf : (S : ℝ) ^ 5 ≤ 4 * (X : ℝ))
    (hm : 1024 * B ≤ (M : ℝ)) (hst : st ∈ Sample.band S ×ˢ Sample.band S)
    (hne : st.1 ≠ st.2)
    (hr : LiftGraph.Rich J (Sample.band S) (range M) I (Sample.bin X M t) st R)
    (hK : K = degree J (Sample.band S) (range M) I (Sample.bin X M t) st ^ 2 /
      (4 * order J I (Sample.bin X M t) st))
    (hF : F = 2 ^ 22 * ((S : ℝ) ^ 4 / K)) (hrich : 76896 ≤ K)
    (hsmall : 256 * F < min B ((S : ℝ) ^ 4))
    (hG : G = 4 * (X : ℝ) ^ (δ / 4) * (4 * X) / V ^ 2) :
    ∃ g : Goldbach19.Rich.System (ℕ × ℕ), g.Selected R ∧
      g.X = vertices J I (Sample.bin X M t) st ∧
      g.out = fixedRow J (Sample.band S) (range M) I (Sample.bin X M t) st ∧
      g.S = S ∧ g.B = B ∧ g.Y = 4 * (X : ℝ) ∧ g.A = B * st.1 * st.2 ∧
      g.G = G ∧ g.F = F ∧ g.K = K ∧ g.H = P ∧
      g.D = degree J (Sample.band S) (range M) I (Sample.bin X M t) st := by
  obtain ⟨hp, hr'⟩ := mem_product.mp hst
  let D := sampleGrid hb hI hs hm
  have lp := D.labels _ hp
  have lr := D.labels _ hr'
  have h := (Nat.coprime_primes lp.prime lr.prime).mpr hne
  obtain ⟨hshift, hupper⟩ := scale_bounds hs lp lr hne rfl
  obtain ⟨hnarrow, h₄⟩ := lt_min_iff.mp hsmall
  have hG₀ : 0 ≤ G := by rw [hG]; positivity
  have hfold : RichDen.Folded J D.θ (4 * (X : ℝ)) G :=
    sample_folded hb.2.1 hc ((div_le_iff₀ (sq_pos_of_pos hb.2.1)).mp hG.symm.le)
  let g : Goldbach19.Rich.System (ℕ × ℕ) := {
    X := vertices J I (Sample.bin X M t) st
    out := fixedRow J (Sample.band S) (range M) I (Sample.bin X M t) st
    α := D.angle h
    j := fun x y s u => edgeJ s u (D.angle h x) (D.angle h y)
    S := S
    B := B
    Y := 4 * (X : ℝ)
    A := B * st.1 * st.2
    G := G
    F := F
    K := K
    H := P
    scales := hs
    fine := hf
    shift := hshift
    upper := hupper
    gpos := hG₀
    hpos := zero_lt_one.trans_le hb.2.2.1
    rich := hrich
    budget := hF
    small := h₄
    narrow := hnarrow
    four := four D (range M) st
    edge := edge D (range M) h
    height := by
      intro x hx' q b hq
      have hθ := original_height hx hb (mem_vertices.mp hx').1.1 hq
      have hw := project_weight hs lp lr (D.projects h hx').left hq zero_lt_one
        (mul_one q).symm (mul_one (st.2 : ℤ)).symm b
      rw [Int.cast_one, div_one] at hw
      change P / 2 ≤ (q : ℝ) + 4 * (X : ℝ) * err (q * D.θ x.1) at hθ
      linarith only [hw, hθ]
    count := by
      intro q hq L hL hLF
      have hl : 2 * L < B := by linarith only [hL, hLF, hnarrow]
      exact (Actual.count D hp hr' h hG₀ hfold hq hL.le hl).trans
        (by linarith only [mul_nonneg hG₀ hL.le]) }
  refine ⟨g, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, hr.count⟩
  · intro p hpath
    obtain ⟨hx', hz, hy, _⟩ := hr.family p hpath
    exact ⟨hx', hz, hy⟩
  · exact fun p hp => (hr.family p hp).2.2.2.1
  · exact fun p hp => (hr.family p hp).2.2.2.2.1
  · exact fun p hp => hK.le.trans (hr.family p hp).2.2.2.2.2.2.2

#print axioms realize

end Goldbach19.Actual
