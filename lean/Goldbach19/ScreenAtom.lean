import Goldbach19.ScreenData
import Goldbach19.TwoFactors

/-! # Keeping the signed residual convolution on the long side -/

namespace Goldbach19.Boxes.SliceScreen

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset PrimeCut Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j k : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {c : Bool × ℕ}

noncomputable def residual (s : Shape (4*X) j) (i l : Part j) :=
  side s ({i,l} : Finset (Part j))ᶜ

noncomputable def term (ψ : ℝ → ℝ) (X : ℕ) (t : AddCircle (1:ℝ)) (J : Finset ℕ)
    (s : Shape (4*X) j) (i l : Part j) (x y n z : ℕ) (u : ℂ) : ℂ :=
  (residual s i l n:ℂ) * (atom (4*X) j l z:ℂ) * u * testWeight ψ X t J (x*z*(y*n))

noncomputable def shortCoeff (ψ : ℝ → ℝ) (X j : ℕ) (t : AddCircle (1:ℝ))
    (l : Part j) (a : ℕ → ℂ) (u : ShortLabel) : ℂ :=
  phaseAt ψ X t u.1 * (a u.2.1 * (atom (4*X) j l u.2.2:ℂ))

noncomputable def longCoeff (s : Shape (4*X) j) (i l : Part j) (b : ℕ → ℂ)
    (m : LongLabel) : ℂ := b m.1 * (residual s i l m.2:ℂ)

private theorem weight_zero (hψ : Cutoff ψ) (hx : 0 < X) (n : ℕ) (hn : 4*X ≤ n) :
    testWeight ψ X t J n = 0 := by
  have h' : 4*(X:ℝ) ≤ n := by exact_mod_cast hn
  simp [testWeight,weights,hψ.zero _ ((one_le_div (by positivity : 0 < 4*(X:ℝ))).mpr h')]

/-- The two ranges differ only by the zero and cutoff endpoints. -/
private theorem shift_range (Y : ℕ) (g : ArithmeticFunction ℝ) (w : ℕ → ℂ) (hw : w Y = 0) :
    (∑ n ∈ Icc 1 Y, (g n:ℂ) * w n) = ∑ n ∈ range Y, (g n:ℂ) * w n := by
  trans ∑ n ∈ range (Y+1), (g n:ℂ) * w n
  · apply sum_subset
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
    intro n hn hmiss
    have he : n = 0 := by
      rw [mem_range] at hn
      rw [mem_Icc] at hmiss
      omega
    simp [he]
  rw [sum_range_succ,hw,mul_zero,add_zero]

theorem atom_rectangle (hψ : Cutoff ψ) (hx : 0 < X) (hne : i ≠ l)
    {x y : ℕ} (hxy : 0 < x*y) :
    atomContribution s i (testWeight ψ X t J) (x*y) =
      ∑ n ∈ Icc 1 (4*X), ∑ z ∈ atomBand (width s l),
        term ψ X t J s i l x y n z (atom (4*X) j i (x*y)) := by
  let w := fun m => (atom (4*X) j i (x*y):ℂ) * testWeight ψ X t J (x*y*m)
  have hw (m : ℕ) (hm : 4*X ≤ m) : w m = 0 := by
    unfold w
    rw [weight_zero hψ hx _ (hm.trans (Nat.le_mul_of_pos_left _ hxy)),mul_zero]
  apply (shift_range (4*X) (rest s i) w (hw _ le_rfl)).trans
  rw [rest_two s hne]
  apply (rectangle (4*X) _ (width_pos s l) _ _ w hw
    (fun _ h => ⟨(band_mem h).1,(band_mem h).2.1⟩)).trans
  refine sum_congr rfl fun n _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z hz => ?_
  unfold w term residual
  rw [band_value _ hz,show x*y*(z*n) = x*z*(y*n) by ring]
  ring

theorem term_zero (hψ : Cutoff ψ) (hx : 0 < X)
    (hb : SliceBlock ψ X δ t J V P j s i l k c) {x y n z : ℕ}
    (hu : x ∈ xs (2^k) (width s i) c) (hy : y ∈ ys (2^k) (width s i) c)
    (hz : z ∈ atomBand (width s l)) (hmiss : ¬ y*n ≤ longEnd X (length s) (2^c.2*width s l))
    (u : ℂ) : term ψ X t J s i l x y n z u = 0 := by
  by_cases hg : residual s i l n = 0
  · simp [term,hg]
  have h := (two_support s hb.distinct hb.five.narrow.flat.product.order hg).2
  have h2 : y*n*(2^c.2*width s l) ≤ 2^80*length s := by
    calc
      _ = n * (2^c.2*y) * width s l := by ring
      _ ≤ n * (2 * width s i) * width s l :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ys_bounds hb hy).2.2)
      _ = 2 * (n * width s i * width s l) := by ring
      _ ≤ 2 * (2^78 * length s) := Nat.mul_le_mul_left 2 h
      _ ≤ 2^80 * length s := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (by decide)
  have hw : 0 < 2^c.2*width s l := Nat.mul_pos (by positivity) (width_pos _ _)
  have hcut : 4*X ≤ x*z*(y*n) := by
    by_contra! hlt
    apply hmiss
    apply (Nat.le_div_iff_mul_le hw).mpr
    refine le_min ?_ h2
    rw [Nat.mul_comm (y*n)]
    exact (Nat.mul_le_mul_right _ (short_bounds hb hu hz).1).trans hlt.le
  rw [term,weight_zero hψ hx _ hcut,mul_zero]

theorem term_phase (a b : ℕ → ℂ) {x y n z : ℕ} (hp : 0 < x*z*(y*n)) :
    term ψ X t J s i l x y n z (a x * b y) =
      ∑ r ∈ J, longCoeff s i l b (y,n) * ((smooth ψ X (longKey (y,n)) (shortKey (r,x,z)):ℂ) *
        labelledPhase (fun u => orbitLabel X t (pairKey u)) (shortCoeff ψ X j t l a)
          longKey (y,n) (r,x,z)) := by
  unfold term testWeight
  rw [weights,ite_eq_right hp.ne',Nat.cast_mul,mul_sum,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have he : fourier ((x*z*(y*n):ℕ):ℤ) (t + sample X r) =
      fourier ((y*n:ℕ):ℤ) ((x*z) • (t + sample X r)) := by
    rw [fourier_apply,fourier_apply,Nat.mul_comm (x*z),natCast_zsmul,natCast_zsmul,mul_smul]
  rw [he]
  simp only [longCoeff,smooth,longKey,shortKey,labelledPhase,pairKey,shortCoeff,phaseAt,orbitLabel]
  ring

end Goldbach19.Boxes.SliceScreen
