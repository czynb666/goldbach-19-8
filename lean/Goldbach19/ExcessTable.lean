import Goldbach19.ExcessSlice
import Goldbach19.SampleLower
import Goldbach19.SampleBase

/-! # A counterexample to the five-factor bound gives a dense prime table

The table uses the original grid translate and all observations. Its
normalization only uses the upper bound for the product length. -/

namespace Goldbach19.Boxes

open ExtendedModel ArcChoice AddCircle Finset EndpointPowers

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxRecDepth 16384
set_option maxHeartbeats 800000

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P T D : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j}

theorem excess_table (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hd : 0 < δ) (h : SliceBudget X δ T D) (hb : FiveBlock ψ X δ t J V P j s)
    (he : (X:ℝ)*(X:ℝ)^(19/8+δ) < (J.card:ℝ)*V^4) :
    ∃ (S : ℕ) (p : Params),
      FiniteScales p (Real.sqrt (4*(X:ℝ))) S J.card (normalized X δ V) P ∧
      let K := ⌈1024 * (4*(X:ℝ)/S)⌉₊
      2^227*J.card*(S:ℝ)^2*(Real.sqrt (4*(X:ℝ)))^(-p.u) ≤
        Sample.energy (Sample.table J S) (Sample.bin X K t) K := by
  obtain ⟨i,l,k,c,hs⟩ := select_five_slice hψ h.pos h.large hb
  obtain ⟨hprime,p,hp,_⟩ := slice_scales hψ hm hd h hs he
  have h0 := h.pos
  have h1 := hb.narrow.flat.product
  have hM : 0 < (length s:ℝ) := Nat.cast_pos.mpr (length_pos s)
  have hu : (length s:ℝ) ≤ (Real.sqrt (4*(X:ℝ)))^2 := by
    rw [Real.sq_sqrt (by positivity)]
    exact_mod_cast h1.upper.le
  refine ⟨2^c.2,p,hp,(Sample.sample_base (V := V) (τ := (X:ℝ)^(δ/4)) hp
    (by positivity) hM h.slack hu).trans ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  exact Sample.slice_energy hψ hm h.pos hs hprime h.log h.one h.divisors h.cost

end Goldbach19.Boxes
