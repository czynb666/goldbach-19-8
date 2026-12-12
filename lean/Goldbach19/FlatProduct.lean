import Goldbach19.FlatAtom
import Goldbach19.ProductCount

/-! # Bounding a selected piece on the actual critical observations -/

namespace Goldbach19.Boxes

open ArithmeticFunction GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Multiplier

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X Y j : ℕ} {δ V P : ℝ} {t : AddCircle (1:ℝ)}
  {J : Finset ℕ} {s : Shape (4*X) j}

theorem rest_range (s : Shape Y j) (hj : j ∈ Icc 1 40) (hl : length s < Y) (i : Part j) :
    ∃ N : ℕ, 0 < N ∧ N ≤ Y ∧ N * width s i ≤ 2^80 * length s ∧
      ∀ n ≤ Y, rest s i n ≠ 0 → n ≤ N := by
  let W := width s i
  have hw : 0 < W := width_pos _ _
  have hW : W ≤ length s := width_le _ _
  have h : W ≤ 2^80 * length s :=
    hW.trans (Nat.le_mul_of_pos_left _ (by positivity))
  refine ⟨min Y (2^80 * length s / W),lt_min (by omega) (Nat.div_pos h hw),
    min_le_left _ _,(Nat.le_div_iff_mul_le hw).mp (min_le_right _ _),?_⟩
  intro n hn hne
  exact le_min hn ((Nat.le_div_iff_mul_le hw).mpr (rest_support s i hj hne))

noncomputable def height (X : ℕ) (δ V : ℝ) : ℝ :=
  V^2 / ((X:ℝ)^(δ/4)*(4*(X:ℝ)))

theorem height_pos (hx : 0 < X) (hv : 0 < V) : 0 < height X δ V := by
  unfold height
  positivity

theorem flat_point (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (hb : ProductBlock ψ X δ t J V P j s)
    (i : FlatIndex j) {B : ℝ} (hp : 0 < B)
    (hf : ∀ n ≤ 4*X, |rest s (.inr i) n| ≤ B)
    {N : ℕ} (hn : 0 < N) (hn' : N ≤ 4*X)
    (hN : N * width s (.inr i) ≤ 2^80 * length s)
    (hz : ∀ n ≤ 4*X, rest s (.inr i) n ≠ 0 → n ≤ N)
    {k : ℕ} (hk : k ∈ J) :
    ‖∑ n ∈ range (4*X), (piece (4*X) j s n:ℂ) * weights ψ X n *
        fourier (n:ℤ) (t + sample X k)‖ ≤
      B * logCost (4*X) * (depth (4*X):ℝ) *
        (10*N + 4*((2:ℝ)^80 * (4*X) + 4*X) / height X δ V) := by
  let x := t + sample X k
  let b := level s (.inr i)
  let W := 2^b
  let f := band (atom (4*X) j (.inr i)) b
  let g := rest s (.inr i)
  let w := fun n : ℕ => weights ψ X n * fourier (n:ℤ) x
  let u := fun m : ℕ => (g m:ℂ) * ∑ a ∈ Ico W (2*W), (f a:ℂ) * w (a*m)
  have hv := hb.block.2.1
  have hy : 0 < 4*X := by positivity
  have hw : 0 < W := by unfold W; positivity
  have hW : W ≤ 4*X := (width_le s (.inr i)).trans hb.upper.le
  have hw' (n : ℕ) (h : 4*X ≤ n) : w n = 0 := by
    have h' : 4*(X:ℝ) ≤ n := by exact_mod_cast h
    unfold w
    rw [weights]
    split
    · exact zero_mul _
    rw [hψ.zero _ ((one_le_div (by positivity : 0 < 4*(X:ℝ))).mpr h')]
    simp
  have he : ∑ n ∈ range (4*X), (piece (4*X) j s n:ℂ) * weights ψ X n *
        fourier (n:ℤ) x = ∑ m ∈ Icc 1 N, u m := by
    simp only [split_piece s (.inr i),mul_assoc]
    apply (rectangle (4*X) W hw f g w hw' (fun _ h => ⟨(band_mem h).1,(band_mem h).2.1⟩)).trans
    symm
    apply sum_subset (Icc_subset_Icc le_rfl hn')
    intro m hm hne
    have h := mem_Icc.mp hm
    have h0 : g m = 0 := by
      by_contra ha
      exact hne (mem_Icc.mpr ⟨h.1,hz m h.2 ha⟩)
    simp only [u,h0,Complex.ofReal_zero,zero_mul]
  have hL := logCost_pos hy
  have hS (m : ℕ) (h : m ∈ Icc 1 N) :
      ‖u m‖ ≤ B * logCost (4*X) * cap (2^b) (m • x) := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    unfold u
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc B]
    apply mul_le_mul (hf m (h2.trans hn')) _ (norm_nonneg _) hp.le
    exact flat_atom hψ hm hx h1 i hW x
  have hA : (N:ℝ) * 2^b ≤ (2:ℝ)^80 * (4*X) := by
    exact_mod_cast hN.trans (Nat.mul_le_mul_left _ hb.upper.le)
  have hD : (b+1:ℝ) ≤ (depth (4*X):ℝ) := by
    have h : b < depth (4*X) := by
      rcases i with i|⟨⟩
      · exact (s.2.1 i).isLt
      · exact s.2.2.isLt
    exact_mod_cast h
  rw [he]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum hS).trans
  rw [← mul_sum,mul_assoc (B * logCost _)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp.le hL.le)
  apply (cap_sum hx hv hb.critical hk hn hn' b hA).trans
  have hH := height_pos (δ := δ) hx hv
  exact mul_le_mul_of_nonneg_right hD (by unfold height at *; positivity)


set_option maxRecDepth 4096 in
theorem flat_large (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (hb : ProductBlock ψ X δ t J V P j s)
    (i : FlatIndex j) {B : ℝ} (hp : 0 < B)
    (hf : ∀ n ≤ 4*X, |rest s (.inr i) n| ≤ B)
    {N : ℕ} (hn : 0 < N) (hn' : N ≤ 4*X)
    (hN : N * width s (.inr i) ≤ 2^80 * length s)
    (hz : ∀ n ≤ 4*X, rest s (.inr i) n ≠ 0 → n ≤ N) :
    V ≤ loss (4*X) * (B * logCost (4*X) * (depth (4*X):ℝ) *
        (10*N + 4*((2:ℝ)^80 * (4*X) + 4*X) / height X δ V)) := by
  have hJ : 0 < (J.card:ℝ) := lt_trans (by positivity) hb.critical.2.1
  apply le_of_mul_le_mul_left _ hJ
  apply LE.le.trans hb.large
  rw [pairing,mul_left_comm (J.card:ℝ) (loss _)]
  apply mul_le_mul_of_nonneg_left _ (loss_pos _).le
  rw [← nsmul_eq_mul,← sum_const]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro k hk
  have hs := hb.block.2.1.trans_le (hb.block.2.2.2 k hk).2.2.1.1
  rw [norm_mul,direction_unit (norm_pos_iff.mp hs),one_mul]
  exact flat_point hψ hm hx hb i hp hf hn hn' hN hz hk

end Goldbach19.Boxes
