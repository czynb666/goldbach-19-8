import Goldbach19.GroupRectangle
import Goldbach19.GroupScale
import Goldbach19.GroupEnergy

/-! # Two dimensions attached to an arbitrary set of factors -/

namespace Goldbach19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j L : ℕ} {δ V P B : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j}

theorem mass_pos {Y : ℕ} (s : Shape Y j) (A : Finset (Part j)) : 0 < mass s A :=
  prod_pos fun _ _ => by positivity

theorem mass_split {Y : ℕ} (s : Shape Y j) (A : Finset (Part j)) :
    mass s A * mass s Aᶜ = length s :=
  prod_mul_prod_compl A (fun i => 2^(level s i))

theorem group_limits (A : Finset (Part j)) (hu : length s < 4*X) :
    1 ≤ groupEnd X s A ∧ groupEnd X s A ≤ 4*X ∧
    groupEnd X s A * mass s A ≤ 4*X ∧
    groupEnd X s A * mass s A ≤ 2^80 * length s := by
  have hw := mass_pos s A
  have hc := mass_pos s Aᶜ
  have ht : mass s A ≤ 4*X :=
    (Nat.le_mul_of_pos_right _ hc).trans ((mass_split s A).le.trans hu.le)
  unfold groupEnd
  refine ⟨le_min ((Nat.le_div_iff_mul_le hw).mpr (by simpa using ht))
    (show 0 < 2^80 * mass s Aᶜ by positivity), (min_le_left _ _).trans (Nat.div_le_self _ _),
    (Nat.le_div_iff_mul_le hw).mp (min_le_left _ _),?_⟩
  refine (Nat.mul_le_mul_right _ (min_le_right _ _)).trans_eq ?_
  rw [mul_assoc, Nat.mul_comm (mass s Aᶜ),mass_split]

noncomputable def groupHeight (s : Shape (4*X) j) (A : Finset (Part j)) : ℝ :=
  2^80 * (mass s A:ℝ)

theorem height_ge (s : Shape (4*X) j) (A : Finset (Part j)) :
    1 ≤ groupHeight s A := by
  have h : 1 ≤ (mass s A:ℝ) := by exact_mod_cast mass_pos s A
  exact h.trans (le_mul_of_one_le_left (zero_le_one.trans h) (by norm_num))

theorem group_sizes (hx : 0 < X) (A : Finset (Part j)) (hu : length s < 4*X)
    (ha : (length s:ℝ) ≤ (mass s A:ℝ)^4)
    (hb : (mass s A:ℝ) ≤ 2*(X:ℝ)^(3/8:ℝ)) :
    let H := groupHeight s A
    let Z := (groupEnd X s A:ℝ)
    H*Z ≤ 2^82*(X:ℝ) ∧ Z ≤ 2^82*(X:ℝ)^(3/4:ℝ) ∧
      Z*H^2 ≤ 2^163*(X:ℝ)^(11/8:ℝ) := by
  obtain ⟨hz,_,h0,h1⟩ := group_limits A hu
  have hp : 0 < (X:ℝ) := by positivity
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hw : 0 < (mass s A:ℝ) := Nat.cast_pos.mpr (mass_pos _ _)
  have hM : 0 < (length s:ℝ) := Nat.cast_pos.mpr (length_pos _)
  have h2 : groupHeight s A * groupEnd X s A ≤ 2^82*(X:ℝ) := by
    have h : (groupEnd X s A:ℝ)*mass s A ≤ 4*(X:ℝ) := by exact_mod_cast h0
    unfold groupHeight
    rw [mul_assoc,mul_comm (mass s A:ℝ)]
    exact (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^80)).trans_eq (by ring)
  refine ⟨h2,long_bound hw hM hx' (by positivity) ha (by exact_mod_cast hu.le)
    (by exact_mod_cast h1),?_⟩
  have h3 : groupHeight s A ≤ 2^80*(2*(X:ℝ)^(3/8:ℝ)) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have hh := height_ge s A
  rw [sq,← mul_assoc,mul_comm (groupEnd X s A:ℝ)]
  apply (mul_le_mul h2 h3 (by linarith) (by positivity)).trans_eq
  rw [show (11/8:ℝ) = 3/8+1 by norm_num,Real.rpow_add_one hp.ne']
  ring

theorem group_bound (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hx : 0 < X)
    (hb : ProductBlock ψ X δ t J V P j s) (A : Finset (Part j))
    (hc : ∀ E : Finset (Part j), ∀ k ≤ 4*X, |side s E k| ≤ B) (hl : 0 < L) :
    let Y := 4*X
    let H := groupHeight s A
    let Z := (groupEnd X s A:ℝ)
    ‖evaluate Y (testWeight ψ X t J) (piece Y j s)‖^2 ≤
      524288*Z*(B^2*((depth Y:ℝ)+1))^2*J.card*(H*L)^2*
      (J.card*diagonal (H*L) Z + 2*rowCost X δ V H Z L) := by
  obtain ⟨hz,hz',_,_⟩ := group_limits A hb.upper
  have hz1 : 1 ≤ (groupEnd X s A:ℝ) := by exact_mod_cast hz
  have hl1 : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have hu : (groupEnd X s A:ℝ)/(2*L) ≤ 4*(X:ℝ) :=
    (div_le_self (by positivity) (by linarith)).trans (by exact_mod_cast hz')
  have hs (k : ℕ) (h : k ∈ groupShort X s A) : 0 < k ∧ (k:ℝ) ≤ groupHeight s A := by
    obtain ⟨h0,h1⟩ := mem_Icc.mp h
    refine ⟨(mass_pos s A).trans_le h0,?_⟩
    unfold groupHeight
    exact_mod_cast h1.trans (min_le_right _ _)
  have ha (k : ℕ) (h : k ∈ groupShort X s A) : ‖(side s A k:ℂ)‖ ≤ B := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hc A k ((mem_Icc.mp h).2.trans (min_le_left _ _))
  have he (m : ℕ) (h : m ∈ Icc 1 (groupEnd X s A)) : ‖(side s Aᶜ m:ℂ)‖ ≤ B := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hc Aᶜ m ((mem_Icc.mp h).2.trans hz')
  have hD (k : ℕ) (h : k ∈ groupShort X s A) : k < 2^depth (4*X) :=
    lt_of_le_of_lt ((mem_Icc.mp h).2.trans (min_le_left _ _))
      (Nat.lt_pow_succ_log_self (by decide) _)
  have hcut (m : ℕ) : AntitoneOn (smooth ψ X m) (groupShort X s A : Set ℕ) ∧
      (∀ k ∈ groupShort X s A, 0 ≤ smooth ψ X m k) ∧
      (∀ k ∈ groupShort X s A, smooth ψ X m k ≤ 1) := by
    obtain ⟨h1,h2,h3⟩ := smooth_bounds hψ hm X m
    exact ⟨h1.antitoneOn _,fun k _ => h2 k,fun k _ => h3 k⟩
  dsimp only
  rw [group_rectangle hψ hx t J s A hb.order]
  exact weighted_group (fun m => (side s Aᶜ m:ℂ)) hx hb.block.2.1 hb.critical
    (height_ge _ _) hz1 hl hu hs (fun i _ => phaseAt_bound i) ha he hD hcut

end Goldbach19.Boxes
