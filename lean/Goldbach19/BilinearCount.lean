import Goldbach19.ReturnSum

/-! # A common scale for the bilinear estimate

The contribution of equal orbit indices is eliminated by integrality
for sparse collisions, and otherwise by the lower bound on the original
pairing. The same amplification length works for the whole observation set.
-/

namespace Goldbach19.Collision

open AddCircle Finset ArcChoice

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- Whether the diagonal must be retained at the level of a single pair. -/
noncomputable def diagonal (D Z : ℝ) : ℝ := if 16384 * D^2 ≤ Z then 0 else 1

private theorem remove_diagonal {K : ℕ} {D Z r : ℝ} (hr : 0 ≤ r)
    (h : (K:ℝ)*Z ≤ 8192 * D^2 * (1+2*r)) :
    (K:ℝ)*Z ≤ 16384 * D^2 * (diagonal D Z + 2*r) := by
  unfold diagonal
  split
  next hz =>
    by_cases hK : K = 0
    · rw [hK,Nat.cast_zero,zero_mul]
      positivity
    have hk : 1 ≤ (K:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hK)
    have h' := hz.trans (le_mul_of_one_le_left ((by positivity : 0 ≤ 16384 * D^2).trans hz) hk)
    linarith only [h',h]
  next => linarith only [h, show 0 ≤ D^2*(1+2*r) by positivity]

variable {X L : ℕ} {V P δ H Z : ℝ} {J S : Finset ℕ} {t : AddCircle (1:ℝ)}

noncomputable def rowCost (X : ℕ) (δ V H Z : ℝ) (L : ℕ) : ℝ :=
  returnBound X δ V (Z/(2*L)) (1/(8*(H*L)))

theorem all_relations (hx : 0 < X) (hv : 0 < V) (hc : Critical X δ t J V P)
    (hh : 1 ≤ H) (hz : 1 ≤ Z) (hl : 0 < L) (hu : Z/(2*L) ≤ 4*(X:ℝ))
    (hs : ∀ a ∈ S, 0 < a ∧ (a:ℝ) ≤ H) :
    (∑ i ∈ J, ∑ j ∈ J, ((relations S (t + sample X i) (t + sample X j) Z).card:ℝ)) * Z ≤
      (J.card:ℝ) * (16384 * (H*L)^2 *
        ((J.card:ℝ)*diagonal (H*L) Z + 2*rowCost X δ V H Z L)) := by
  have hp := zero_lt_one.trans_le hh
  have hz' := zero_lt_one.trans_le hz
  let θ (i : ℕ) := t + sample X i
  let W (i j : ℕ) := ((returns (θ i) (θ j) (Z/(2*L)) (1/(8*(H*L)))).card:ℝ)
  rw [sum_mul,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ j ∈ J, 16384 * (H*L)^2 * (diagonal (H*L) Z + 2*W i j) := by
      refine sum_le_sum fun j _ => ?_
      exact remove_diagonal (Nat.cast_nonneg _) (pair_count S (θ i) (θ j) hh hz' hl hs)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib, sum_const,nsmul_eq_mul,← mul_sum]
      have hr : ∑ j ∈ J, W i j ≤ rowCost X δ V H Z L :=
        return_row hx hv hc hi (by positivity) (by positivity) hu
      gcongr

/-- A bilinear sum evaluated at a common list of additive observations. -/
noncomputable def pairing (X : ℕ) (t : AddCircle (1:ℝ)) (J : Finset ℕ) (ρ : ℕ → ℂ)
    (S E : Finset ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑ i ∈ J, ρ i * ∑ s ∈ S, ∑ m ∈ E,
    a s * b m * fourier ((s*m:ℕ):ℤ) (t + sample X i)

noncomputable def cost (B D : ℝ) (E : Finset ℕ) (b : ℕ → ℂ) :=
  524288 * (∑ m ∈ E, ‖b m‖^2) * B^2 * D^2

/-- The estimate prior to absorbing the diagonal. -/
theorem pairing_bound {ρ : ℕ → ℂ} {E : Finset ℕ} {a b : ℕ → ℂ} {B : ℝ}
    (hx : 0 < X) (hv : 0 < V) (hc : Critical X δ t J V P)
    (hh : 1 ≤ H) (hz : 1 ≤ Z) (hl : 0 < L) (hu : Z/(2*L) ≤ 4*(X:ℝ))
    (hs : ∀ a ∈ S, 0 < a ∧ (a:ℝ) ≤ H)
    (hρ : ∀ i ∈ J, ‖ρ i‖ ≤ 1) (ha : ∀ s ∈ S, ‖a s‖ ≤ B)
    (hm : ∀ m ∈ E, (m:ℝ) ≤ Z) :
    ‖pairing X t J ρ S E a b‖^2 ≤
      cost B (H*L) E b * J.card *
        ((J.card:ℝ)*diagonal (H*L) Z + 2*rowCost X δ V H Z L) := by
  have he := bilinear J (fun i => t + sample X i) ρ S E a b hz hρ ha hm
  rw [relation_sum J S (fun i => t + sample X i) Z] at he
  have hf := mul_le_mul_of_nonneg_left (all_relations hx hv hc hh hz hl hu hs)
    (by positivity : 0 ≤ 32 * (∑ m ∈ E, ‖b m‖^2) * B^2)
  apply he.trans
  unfold cost
  linarith only [hf]

private theorem absorb {N v D Z W C : ℝ} (hn : 0 < N)
    (h : (N*v)^2 ≤ C*N*(N*diagonal D Z + 2*W))
    (hd : 16384*D^2 ≤ Z ∨ 2*C ≤ v^2) :
    N*v^2 ≤ 4*C*W := by
  apply le_of_mul_le_mul_left _ hn
  unfold diagonal at h
  split at h
  · linarith only [h, sq_nonneg (N*v)]
  next h' =>
    have h'' := hd.resolve_left h'
    linarith only [h,mul_le_mul_of_nonneg_left h'' (sq_nonneg N)]

/-- A finite common-coefficient version of the pair step. Here v is the
per-observation height retained in the pairing. The original V is still
used for every return count. -/
theorem bilinear_count {ρ : ℕ → ℂ} {E : Finset ℕ} {a b : ℕ → ℂ} {B v : ℝ}
    (hx : 0 < X) (hv : 0 < V) (hc : Critical X δ t J V P)
    (hh : 1 ≤ H) (hz : 1 ≤ Z) (hl : 0 < L) (hu : Z/(2*L) ≤ 4*(X:ℝ))
    (hs : ∀ a ∈ S, 0 < a ∧ (a:ℝ) ≤ H)
    (hρ : ∀ i ∈ J, ‖ρ i‖ ≤ 1) (ha : ∀ s ∈ S, ‖a s‖ ≤ B)
    (hm : ∀ m ∈ E, (m:ℝ) ≤ Z) (hv' : 0 < v)
    (hpair : (J.card:ℝ)*v ≤ ‖pairing X t J ρ S E a b‖)
    (hd : 16384*(H*L)^2 ≤ Z ∨ 2*cost B (H*L) E b ≤ v^2) :
    (J.card:ℝ)*v^2 ≤ 4*cost B (H*L) E b * rowCost X δ V H Z L := by
  have hn : 0 < (J.card:ℝ) := lt_trans (by positivity) hc.2.1
  exact absorb hn ((pow_le_pow_left₀ (by positivity) hpair 2).trans
    (pairing_bound hx hv hc hh hz hl hu hs hρ ha hm)) hd

end Goldbach19.Collision
