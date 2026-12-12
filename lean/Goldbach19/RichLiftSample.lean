import Goldbach19.RichLiftGraph
import Goldbach19.SampleTable

/-! # The fine grid for the original translated samples -/

namespace Goldbach19.RichLift

open AddCircle ArcChoice Collision Finset Sample

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable section

def point (X : ℕ) (t : AddCircle (1 : ℝ)) (i : ℕ) : ℝ :=
  (equivIco 1 0 (t + sample X i)).val

def midpoint (K j : ℕ) : ℝ := ((j : ℝ) + 1 / 2) / K

variable {X K N : ℕ} {B δ V P : ℝ} {ψ : ℝ → ℝ} {t : AddCircle (1 : ℝ)}
  {T : Finset ℕ} {I : Finset (ℕ × ℕ)}

lemma point_coe (X : ℕ) (t : AddCircle (1 : ℝ)) (i : ℕ) :
    (point X t i : AddCircle (1 : ℝ)) = t + sample X i := by
  rw [point, coe_equivIco]

theorem err_eq_norm (u : ℝ) : err u = ‖(u : AddCircle (1 : ℝ))‖ := UnitAddCircle.norm_eq.symm

theorem sample_radius (hK : 1024 * B ≤ K) (hB : 0 < B) (w : ℕ × ℕ) :
    err (w.2 * point X t w.1 - midpoint K (bin X K t w)) ≤ 1 / (2 * 1024 * B) := by
  have hk : 0 < K := Nat.cast_pos.mp ((by positivity : 0 < 1024 * B).trans_le hK)
  rw [err_eq_norm, AddCircle.coe_sub, ← nsmul_eq_mul, AddCircle.coe_nsmul, point_coe]
  refine (center_close hk (orbitLabel X t w)).trans (one_div_le_one_div_of_le (by positivity) ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hK (by norm_num)

lemma band_label {p : ℕ} (hp : p ∈ band N) : Label (N : ℝ) p := by
  obtain ⟨h, hprime⟩ := mem_filter.mp hp
  obtain ⟨hl, hu⟩ := mem_Ico.mp h
  exact ⟨hprime, by exact_mod_cast hl, by exact_mod_cast hu⟩

/-- Any retained subtable works. The parameter `N` is the natural lower
endpoint of the prime band; the scales used after sampling are all real. -/
def sampleGrid (hb : Block ψ X δ t T V P) (hI : I ⊆ table T N)
    (H : Scales (N : ℝ) B (4 * (X : ℝ))) (hK : 1024 * B ≤ K) :
    Grid (N : ℝ) B (4 * (X : ℝ)) T (band N) I (bin X K t) where
  θ := point X t
  c := midpoint K
  scales := H
  labels := fun _ hp => band_label hp
  kept := hI
  spacing := by
    intro i hi j hj hne
    rw [err_eq_norm, AddCircle.coe_sub, point_coe, point_coe, ← dist_eq_norm]
    exact hb.separated hi hj hne
  centers := by
    intro w _
    have hB := H.bpos
    have hk : 0 < K := Nat.cast_pos.mp ((by positivity : 0 < 1024 * B).trans_le hK)
    have h : (bin X K t w : ℝ) + 1 ≤ K := by
      exact_mod_cast Nat.succ_le_of_lt (cell_lt hk (orbitLabel X t w))
    unfold midpoint
    refine ⟨by positivity, (div_lt_iff₀ (by positivity : 0 < (K : ℝ))).mpr ?_⟩
    linarith only [h]
  radius := fun w _ => sample_radius hK H.bpos w

theorem sample_twoCells (hb : Block ψ X δ t T V P) (hI : I ⊆ table T N)
    (H : Scales (N : ℝ) B (4 * (X : ℝ))) :
    LiftGraph.TwoCells I (bin X ⌈1024 * B⌉₊ t) :=
  (sampleGrid hb hI H (Nat.le_ceil _)).twoCells

#print axioms sample_twoCells

end

end Goldbach19.RichLift
