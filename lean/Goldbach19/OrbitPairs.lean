import Goldbach19.JointSieve
import Goldbach19.OrbitChord
import Goldbach19.OrbitReturns
import Goldbach19.TranslatePairs

/-! # Counting linear relations by short simultaneous returns

The parameter L is free. All pairs can use the same L, including those
with a single relation. We require no lattice rank or dyadic multiplicity
selection. The additive constant comes from coincident orbit indices. -/

namespace Goldbach19.Collision

open AddCircle Finset

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

noncomputable def relations (S : Finset ℕ) (θ φ : AddCircle (1:ℝ)) (Z : ℝ) :=
  (S ×ˢ S).filter fun p => ‖p.1 • θ - p.2 • φ‖ ≤ 1/(8*Z)

noncomputable def returns (θ φ : AddCircle (1:ℝ)) (U R : ℝ) :=
  (range (⌊U⌋₊ + 1)).filter fun z => 0 < z ∧ ‖z • θ‖ ≤ R ∧ ‖z • φ‖ ≤ R

theorem mem_returns {θ φ : AddCircle (1:ℝ)} {U R : ℝ} {z : ℕ} (hu : 0 ≤ U) :
    z ∈ returns θ φ U R ↔ 0 < z ∧ (z:ℝ) ≤ U ∧ ‖z • θ‖ ≤ R ∧ ‖z • φ‖ ≤ R := by
  rw [returns,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff hu]
  tauto

private theorem rearrange {K L M Z D W : ℝ}
    (hk : 0 ≤ K) (hm : 0 < M) (hz : Z ≤ 2*M*L)
    (h : K*L*(M/2)^2 ≤ (32*D)^2*(M*W)) :
    K*Z ≤ 8192*D^2*W := by
  apply le_of_mul_le_mul_right _ hm
  linarith only [h,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hk) hm.le]

/-- A finite transference inequality, including repeated and rational orbits. -/
theorem pair_count (S : Finset ℕ) (θ φ : AddCircle (1:ℝ)) {H Z : ℝ} {L : ℕ}
    (hh : 1 ≤ H) (hz : 0 < Z) (hl : 0 < L)
    (hs : ∀ a ∈ S, 0 < a ∧ (a:ℝ) ≤ H) :
    ((relations S θ φ Z).card:ℝ) * Z ≤ 8192 * (H*L)^2 *
      (1 + 2 * ((returns θ φ (Z/(2*L)) (1/(8*(H*L)))).card:ℝ)) := by
  let M := ⌊Z/(2*L)⌋₊ + 1
  let I := Icc 0 ⌊H*L⌋₊
  let K := relations S θ φ Z
  let F (a b : ℕ) := ‖∑ m ∈ range M, fourier (a:ℤ) (m • θ) *
    fourier (b:ℤ) (m • (-φ))‖^2
  have hp := zero_lt_one.trans_le hh
  have hd : 1 ≤ H*L := one_le_mul_of_one_le_of_one_le hh
    (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hl.ne'))
  have hb (a : ℕ) (ha : a ∈ I) : (a:ℝ) ≤ H*L :=
    (Nat.cast_le.mpr (mem_Icc.mp ha).2).trans (Nat.floor_le (by positivity))
  have hm (m : ℕ) (h : m ∈ range M) : (m:ℝ)*L ≤ Z/2 := by
    have h' := (Nat.le_floor_iff (by positivity : 0 ≤ Z/(2*L:ℝ))).mp
      (Nat.lt_succ_iff.mp (mem_range.mp h))
    linarith only [(le_div_iff₀ (by positivity : (0:ℝ) < 2*L)).mp h']
  have hM : Z ≤ 2*(M:ℝ)*L := by
    have h' := (div_lt_iff₀ (by positivity : (0:ℝ) < 2*L)).mp (Nat.lt_floor_add_one (Z/(2*L:ℝ)))
    unfold M
    push_cast
    linarith
  have hK (p : ℕ × ℕ) (h : p ∈ K) : 0 < p.1 ∧ (p.1:ℝ) ≤ H ∧ (p.2:ℝ) ≤ H := by
    obtain ⟨ha,hb'⟩ := mem_product.mp (mem_filter.mp h).1
    exact ⟨(hs _ ha).1,(hs _ ha).2,(hs _ hb').2⟩
  have ht : (K.card:ℝ)*L*((M:ℝ)/2)^2 ≤ ∑ a ∈ I, ∑ b ∈ I, F a b := by
    apply translated_sum K L hp.le hK F (fun _ _ => sq_nonneg _)
    intro p p' q q' l hl'
    apply pow_le_pow_left₀ (by positivity) _ 2
    exact orbit_chord hz hl' hm (mem_filter.mp p').2 (mem_filter.mp q').2
  apply rearrange (Nat.cast_nonneg _) (by unfold M; positivity) hM
  apply ht.trans
  exact (joint_sieve (range M) (fun m => m • θ) (fun m => m • (-φ))
    I I hd hb hb).trans (mul_le_mul_of_nonneg_left (orbit_returns M θ φ
      (by positivity : 0 ≤ 1/(8*(H*L)))) (sq_nonneg _))

end Goldbach19.Collision
