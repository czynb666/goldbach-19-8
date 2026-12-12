import Goldbach19.SamplePrime
import Goldbach19.ScreenWeights
import Goldbach19.WindowKeys

/-! # Two screened sums with the original observation phases -/

namespace Goldbach19.Sample

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Boxes Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j k : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {c : Bool × ℕ}

theorem band_bounds (hb : SliceBlock ψ X δ t J V P j s i l k c)
    {p : ℕ} (hp : p ∈ band (2^c.2)) : 0 < p ∧ p ≤ 4*X := by
  obtain ⟨hp,hprime⟩ := mem_filter.mp hp
  exact ⟨hprime.pos,(mem_Ico.mp hp).2.le.trans ((Nat.mul_le_mul_left _ hb.upper).trans hb.inside)⟩

theorem long_bounds (_hb : SliceBlock ψ X δ t J V P j s i l k c)
    {m : ℕ × ℕ} (hu : m ∈ longTable X (2^k) (2^c.2) (length s)) :
    m.1 ∈ Icc 1 (4*X) ∧ m.2 ∈ Icc 1 (4*X) ∧ freq m ∈ Icc 1 (4*X) ∧
      freq m * 2^c.2 ≤ 2^81*length s := by
  obtain ⟨hmem,hf⟩ := mem_filter.mp hu
  obtain ⟨hm,hn⟩ := mem_product.mp hmem
  have h1 := (mem_Ico.mp hm).1
  have h2 := (mem_Icc.mp hn).1
  have hle := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2:ℕ)^c.2)).trans
    (hf.trans (min_le_left _ _))
  exact ⟨mem_Icc.mpr ⟨h1,(Nat.le_mul_of_pos_right _ h2).trans hle⟩,hn,
    mem_Icc.mpr ⟨Nat.mul_pos h1 h2,hle⟩,hf.trans (min_le_right _ _)⟩

noncomputable def shortCoeff (ψ : ℝ → ℝ) (X : ℕ) (t : AddCircle (1:ℝ))
    (a : ℕ → ℂ) (w : ℕ × ℕ) : ℂ := phaseAt ψ X t w.1 * a w.2

noncomputable def longCoeff (s : Shape (4*X) j) (i : Part j) (b : ℕ → ℂ) (m : ℕ × ℕ) : ℂ :=
  b m.1 * (rest s i m.2:ℂ)

noncomputable def primeTest (ψ : ℝ → ℝ) (X : ℕ) (t : AddCircle (1:ℝ)) (J : Finset ℕ)
    (s : Shape (4*X) j) (i : Part j) (k S : ℕ) (a b : ℕ → ℂ) : ℂ :=
  screenedSum (table J S) (longTable X (2^k) S (length s)) X t id freq
    (shortCoeff ψ X t a) (longCoeff s i b) (windowKeys (4*X) (width s i) Prod.snd Prod.fst)
    Prod.snd (fun m => smooth ψ X (freq m))

theorem test_eq (hb : SliceBlock ψ X δ t J V P j s i l k c) (a b : ℕ → ℂ) :
    primeTest ψ X t J s i k (2^c.2) a b =
      ∑ m ∈ longTable X (2^k) (2^c.2) (length s), ∑ p ∈ band (2^c.2),
        if p*m.1 ∈ atomBand (width s i) then
          (rest s i m.2:ℂ) * ((a p * b m.1) * testWeight ψ X t J (p*m.1*m.2)) else 0 := by
  unfold primeTest screenedSum table
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hu,_,hf,_⟩ := long_bounds hb hm
  rw [sum_product_right,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hp0,hpY⟩ := band_bounds hb hp
  have hpos : 0 < p*freq m := Nat.mul_pos hp0 (mem_Icc.mp hf).1
  rw [mul_sum]
  have hwin (r : ℕ) := screened_window (x:=@Prod.snd ℕ ℕ) (y:=@Prod.fst ℕ ℕ)
    (s:=(r,p)) (m:=m) (f:=labelledPhase (fun w => orbitLabel X t (id w))
      (shortCoeff ψ X t a) freq) (width_pos s i) (Y:=4*X) hpY (mem_Icc.mp hu).1
  unfold atomBand
  by_cases h : p*m.1 ∈ Ico (width s i) (2*width s i)
  · rw [ite_eq_left h,show p*m.1*m.2 = p*freq m by rw [freq,mul_assoc],
      testWeight,weights,ite_eq_right hpos.ne',Nat.cast_mul,mul_sum,mul_sum,mul_sum]
    refine sum_congr rfl fun r _ => ?_
    have he : fourier ((p*freq m:ℕ):ℤ) (t + sample X r) =
        fourier (freq m:ℤ) (p • (t + sample X r)) := by
      rw [fourier_apply,fourier_apply,Nat.mul_comm p,natCast_zsmul,natCast_zsmul,mul_smul]
    rw [he,hwin r,ite_eq_left h]
    simp only [longCoeff,shortCoeff,phaseAt,labelledPhase,orbitLabel,id_eq,smooth]
    ring
  · rw [ite_eq_right h]
    refine sum_eq_zero fun r _ => ?_
    rw [hwin r,ite_eq_right h,mul_zero,mul_zero]

theorem prime_split (hψ : Cutoff ψ) (hx : 0 < X)
    (hb : SliceBlock ψ X δ t J V P j s i l k c) (hc : c.1 = true)
    (a b : Bool → ℕ → ℂ)
    (hab : ∀ x y : ℕ, 0 < x → 0 < y → (atom (4*X) j i (x*y):ℂ) =
      a false x * b false y + a true x * b true y) :
    slicePairing ψ X t J s i (2^k) c = primeTest ψ X t J s i k (2^c.2) (a false) (b false)
      + primeTest ψ X t J s i k (2^c.2) (a true) (b true) := by
  rw [prime_pairing_rect hψ hx hb hc,test_eq hb,test_eq hb,← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [hab p m.1 (band_bounds hb hp).1 (mem_Icc.mp (long_bounds hb hm).1).1]
  split <;> ring

private theorem flat_at_four (hb : SliceBlock ψ X δ t J V P j s i l k c) :
    1 ≤ ‖(atom (4*X) j l 4:ℂ)‖ := by
  obtain ⟨a,rfl⟩ := hb.five.flat l hb.right
  rcases a with a | ⟨⟩
  · rw [atom,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne (by decide),
      Nat.cast_one,Complex.ofReal_one,norm_one]
  rw [atom,ArithmeticFunction.log_apply,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  rw [show ((4:ℕ):ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
/-- Selection is made after the complete signed sum, with the same table in both tests. -/
theorem choose_test (hψ : Cutoff ψ) (hx : 0 < X)
    (hb : SliceBlock ψ X δ t J V P j s i l k c) (hc : c.1 = true) :
    ∃ a b : ℕ → ℂ,
      (∀ x ∈ Icc 1 (4*X), ‖a x‖ ≤ 1 + Real.log (4*(X:ℝ))) ∧
      (∀ y ∈ Icc 1 (4*X), ‖b y‖ ≤ 1 + Real.log (4*(X:ℝ))) ∧
      (J.card:ℝ)*V ≤ 4*(depth (4*X):ℝ)*loss (4*X)*‖primeTest ψ X t J s i k (2^c.2) a b‖ := by
  obtain ⟨a,b,hab,ha,hu⟩ := screen_weights hx hb
  let f (e : Bool) := primeTest ψ X t J s i k (2^c.2) (a e) (b e)
  obtain ⟨e,he⟩ : ∃ e, ‖f false‖ + ‖f true‖ ≤ 2*‖f e‖ := by
    rcases le_total ‖f false‖ ‖f true‖ with h | h
    · exact ⟨true, by linarith⟩
    · exact ⟨false, by linarith⟩
  refine ⟨a e,b e,?_,fun y hy => hu e y (mem_Icc.mp hy).1 (mem_Icc.mp hy).2,?_⟩
  · intro x hx'
    obtain ⟨h1,h2⟩ := mem_Icc.mp hx'
    have h := ha e x 4 h1 h2 (by decide) (by omega)
    rw [norm_mul] at h
    exact (le_mul_of_one_le_right (norm_nonneg _) (flat_at_four hb)).trans h
  · have h := hb.large
    rw [prime_split hψ hx hb hc a b hab] at h
    have hl := loss_pos (4*X)
    apply h.trans
    exact (mul_le_mul_of_nonneg_left ((norm_add_le (f false) (f true)).trans he)
      (by positivity : 0 ≤ 2*(depth (4*X):ℝ)*loss (4*X))).trans_eq
      (show 2*(depth (4*X):ℝ)*loss (4*X)*(2*‖f e‖) = 4*(depth (4*X):ℝ)*loss (4*X)*‖f e‖ by ring)

end Goldbach19.Sample
