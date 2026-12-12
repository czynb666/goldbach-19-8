import Goldbach19.ExactRectangle
import Goldbach19.AtomScale

/-! # Testing a single zeta or log atom on the original observations -/

namespace Goldbach19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j L : ℕ} {δ V P C : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j}

theorem level_lt_depth {Y : ℕ} (s : Shape Y j) (i : Part j) : level s i < depth Y := by
  rcases i with i|i
  · exact (s.1 i).isLt
  rcases i with i|⟨⟩
  · exact (s.2.1 i).isLt
  exact s.2.2.isLt

private theorem energy_long (s : Shape (4*X) j) (i : Part j)
    (hb : ∀ m ≤ 4*X, |rest s i m| ≤ C) :
    (∑ m ∈ longSide X (width s i), ‖(rest s i m:ℂ)‖^2) ≤
      (4*(X:ℝ)/width s i)*C^2 := by
  have hw := width_pos s i
  calc
    _ ≤ ∑ _m ∈ longSide X (width s i), C^2 := by
      refine sum_le_sum fun m h => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact hb m (long_mem hw h).2.1
    _ = (↑(4*X / width s i:ℕ):ℝ) * C^2 := by
      simp only [longSide,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (4*X) (width s i)

/-- Finite bound, with the original cutoff, phase and long coefficients. -/
theorem single_atom (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (hb : ProductBlock ψ X δ t J V P j s) (i : FlatIndex j)
    (hcoef : ∀ m ≤ 4*X, |rest s (.inr i) m| ≤ C)
    (hl : 0 < L) (hsmall : 16384 * (2*(width s (.inr i):ℝ)*L)^2 ≤
      4*(X:ℝ)/width s (.inr i)) :
    let W := (width s (.inr i):ℝ)
    let Z := 4*(X:ℝ)/W
    ‖evaluate (4*X) (testWeight ψ X t J) (piece (4*X) j s)‖^2 ≤
      1048576 * Z * (C * logCost (4*X) * (depth (4*X):ℝ))^2 *
        J.card * (2*W*L)^2 * rowCost X δ V (2*W) Z L := by
  let r := level s (.inr i)
  let W := width s (.inr i)
  let Z := 4*(X:ℝ)/W
  let H := 2*(W:ℝ)
  let Y := 4*X
  let S := Ico W (2*W)
  have hy : 0 < 4*X := by omega
  have hw : 0 < W := width_pos _ _
  have hw' : W ≤ 4*X := (width_le s (.inr i)).trans hb.upper.le
  have hw1 : 1 ≤ (W:ℝ) := by exact_mod_cast hw
  have hh : 1 ≤ H := by unfold H; linarith
  have hz : 1 ≤ Z := by
    apply (one_le_div (show 0 < (W:ℝ) by positivity)).mpr
    exact_mod_cast hw'
  have hu : Z/(2*L) ≤ 4*(X:ℝ) := by
    have hl' : 1 ≤ (L:ℝ) := by exact_mod_cast hl
    apply (div_le_self (zero_le_one.trans hz) (by linarith : (1:ℝ) ≤ 2*L)).trans
    exact div_le_self (by positivity) hw1
  have hs (a : ℕ) (h : a ∈ S) : 0 < a ∧ (a:ℝ) ≤ H := by
    obtain ⟨ha,hh'⟩ := mem_Ico.mp h
    exact ⟨hw.trans_le ha,by unfold H; exact_mod_cast hh'.le⟩
  have ha (a : ℕ) (h : a ∈ S) : ‖(atom (4*X) j (.inr i) a:ℂ)‖ ≤ logCost (4*X) := by
    obtain ⟨_,hn,hb'⟩ := flat_values hy i
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn a)]
    exact hb' a ((mem_Ico.mp h).2.trans_le (Nat.mul_le_mul_left 2 hw'))
  have hS (a : ℕ) (h : a ∈ S) : W ≤ a ∧ a < W + 2^r := by
    rw [show 2^r = W from rfl,← two_mul]
    exact mem_Ico.mp h
  have hcut (m : ℕ) : AntitoneOn (smooth ψ X m) (S : Set ℕ) ∧
      (∀ k ∈ S, 0 ≤ smooth ψ X m k) ∧ (∀ k ∈ S, smooth ψ X m k ≤ 1) := by
    obtain ⟨hc,h0,h1⟩ := smooth_bounds hψ hm X m
    exact ⟨hc.antitoneOn _,fun k _ => h0 k,fun k _ => h1 k⟩
  have hf := weighted_sparse (E := longSide X W) (fun m => (rest s (.inr i) m:ℂ))
    hx hb.block.2.1 hb.critical hh hz hl hu hsmall hs
    (fun a _ => phaseAt_bound (ψ := ψ) (X := X) (t := t) a)
    ha (fun _ h => (long_mem hw h).2.2) hS hcut
  have hv := hb.block.2.1
  have hlc := logCost_pos hy
  have hrow : 0 ≤ rowCost X δ V H Z L := by
    have hz' := zero_lt_one.trans_le hz
    have hh' := zero_lt_one.trans_le hh
    unfold rowCost returnBound partnerBound
    positivity
  have hdepth : (r:ℝ)+1 ≤ (depth (4*X):ℝ) := by
    exact_mod_cast (show r + 1 ≤ depth (4*X) from level_lt_depth s (.inr i))
  have hed := energy_long s (.inr i) hcoef
  have hc := pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right hdepth hlc.le) 2
  dsimp only
  rw [exact_rectangle hψ hx t J s (.inr i)]
  apply hf.trans
  change _ ≤ 1048576 * Z * (C * logCost Y * (depth Y:ℝ))^2 *
      J.card * (H*L)^2 * rowCost X δ V H Z L
  have hz' := zero_lt_one.trans_le hz
  calc
    _ ≤ 1048576 * (Z*C^2) * ((depth (4*X):ℝ)*logCost (4*X))^2 *
          J.card * (H*L)^2 * rowCost X δ V H Z L := by gcongr
    _ = _ := by unfold Y; ring

end Goldbach19.Boxes
