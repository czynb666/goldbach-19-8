import Goldbach19.SamplePairing
import Goldbach19.SampleSieve
import Goldbach19.ScreenFibres

/-! # Lower bound for the full fine-grid energy of the selected prime band -/

namespace Goldbach19.Sample

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Boxes Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j k : ℕ} {δ V P T D F : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {c : Bool × ℕ}

private theorem long_coeff_le (hb : SliceBlock ψ X δ t J V P j s i l k c)
    (hT : 1 + Real.log (4*(X:ℝ)) ≤ T)
    (hD : ∀ n ∈ Icc 1 (4*X), (n.divisors.card:ℝ) ≤ D)
    (b : ℕ → ℂ) (hu : ∀ y ∈ Icc 1 (4*X), ‖b y‖ ≤ 1 + Real.log (4*(X:ℝ)))
    (m : ℕ × ℕ) (hm : m ∈ longTable X (2^k) (2^c.2) (length s)) :
    ‖longCoeff s i b m‖ ≤ T^2*D^80 := by
  obtain ⟨hy,hn,_⟩ := long_bounds hb hm
  obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
  have h1 : 1 ≤ (m.2:ℝ) := by exact_mod_cast hn1
  have h2 : (m.2:ℝ) ≤ 4*(X:ℝ) := by exact_mod_cast hn2
  have hlog : 1 + Real.log m.2 ≤ T :=
    (add_le_add le_rfl (Real.log_le_log (zero_lt_one.trans_le h1) h2)).trans hT
  have hd := pow_le_pow_left₀ (Nat.cast_nonneg _) (hD _ hn) 80
  have hr := rest_coefficient s i hb.five.narrow.flat.product.order hn1
  have hbt := (hu m.1 hy).trans hT
  rw [longCoeff,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ T * (D^80 * T) := mul_le_mul hbt (hr.trans (mul_le_mul hd hlog
      (add_nonneg zero_le_one (Real.log_nonneg h1)) (by positivity)))
      (abs_nonneg _) ((norm_nonneg _).trans hbt)
    _ = _ := by ring

set_option maxRecDepth 4096 in
theorem test_bins (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hb : SliceBlock ψ X δ t J V P j s i l k c)
    (hT : 1 + Real.log (4*(X:ℝ)) ≤ T) (hd : 1 ≤ D)
    (hD : ∀ n ∈ Icc 1 (4*X), (n.divisors.card:ℝ) ≤ D)
    (a b : ℕ → ℂ) (ha : ∀ x ∈ Icc 1 (4*X), ‖a x‖ ≤ 1 + Real.log (4*(X:ℝ)))
    (hu : ∀ y ∈ Icc 1 (4*X), ‖b y‖ ≤ 1 + Real.log (4*(X:ℝ))) :
    let S := (2:ℕ)^c.2
    let B := 4*(X:ℝ)/S
    let K := ⌈1024*B⌉₊
    ‖primeTest ψ X t J s i k S a b‖^2 ≤
      32*B*(2^81*(length s:ℝ)/S)*(T*(T^2*D^80*D)*((depth (4*X):ℝ)+1)^3)^2 *
        (1024*energy (table J S) (bin X K t) K) := by
  intro S B K
  have hs : 0 < (S:ℝ) := by unfold S; positivity
  have hB : 1 ≤ B := by
    rw [show B = 4*(X:ℝ)/S from rfl,one_le_div hs]
    exact_mod_cast hb.upper.trans ((width_le s i).trans hb.five.narrow.flat.product.upper.le)
  let E := longTable X (2^k) S (length s)
  let cuts := windowKeys (4*X) (width s i) (@Prod.snd ℕ ℕ) (@Prod.fst ℕ ℕ)
  have hp (w) (hw : w ∈ table J S) := band_bounds hb (mem_product.mp hw).2
  have hdepth : 4*X < 2^depth (4*X) := Nat.lt_pow_succ_log_self (by decide) _
  refine screened_bins (E:=E) (X:=X) (t:=t) (d:=depth (4*X)) (A:=T) (C:=T^2*D^80)
    (Z:=2^81*(length s:ℝ)/S) freq (shortCoeff ψ X t a) (longCoeff s i b) cuts Prod.snd
    (fun m => smooth ψ X (freq m)) hB rfl (by positivity) (zero_le_one.trans hd)
    ?_ ?_ ?_ (long_coeff_le hb hT hD b hu) ?_ ?_ (fun m => smooth_bounds hψ hm X _)
  · intro m h
    obtain ⟨_,_,hf,hz⟩ := long_bounds hb h
    refine ⟨(mem_Icc.mp hf).1,(le_div_iff₀ hs).mpr ?_,(le_div_iff₀ hs).mpr ?_⟩
    · exact_mod_cast hz
    · exact_mod_cast (mem_filter.mp h).2.trans (min_le_left _ _)
  · intro u h
    obtain ⟨m,hm',rfl⟩ := mem_image.mp h
    have hf := (long_bounds hb hm').2.2.1
    exact (Nat.cast_le.mpr (screen_long_fibre E _ (mem_Icc.mp hf).1)).trans (hD _ hf)
  · intro w hw
    rw [shortCoeff,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (phaseAt_bound _)).trans
      ((ha w.2 (mem_Icc.mpr (hp w hw))).trans hT)
  · intro r hr w hw
    exact (windowKeys_le (x:=@Prod.snd ℕ ℕ) (s:=w) (hp w hw).2 hr).trans_lt hdepth
  · exact fun w hw => (hp w hw).2.trans_lt hdepth

set_option maxRecDepth 4096 in
theorem prime_energy (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (hb : SliceBlock ψ X δ t J V P j s i l k c) (hc : c.1 = true)
    (hT : 1 + Real.log (4*(X:ℝ)) ≤ T) (hd : 1 ≤ D)
    (hD : ∀ n ∈ Icc 1 (4*X), (n.divisors.card:ℝ) ≤ D)
    (hbudget : 4*(depth (4*X):ℝ)*loss (4*X)*screenCost T (T^2*D^80) D D (depth (4*X)) 3 ≤ F) :
    let S := (2:ℕ)^c.2
    let K := ⌈1024 * (4*(X:ℝ)/S)⌉₊
    (J.card:ℝ)^2 * V^2 * (S:ℝ)^2 / (32*1024*F^2*2^80*(4*(X:ℝ))*length s) ≤
      energy (table J S) (bin X K t) K := by
  intro S K
  obtain ⟨a,b,ha,hu,he⟩ := choose_test hψ hx hb hc
  have hy : 1 ≤ 4*(X:ℝ) := by exact_mod_cast (show 1 ≤ 4*X by omega)
  have hT' := (add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg hy)).trans_le hT
  have hD' := zero_lt_one.trans_le hd
  have hd' : 1 ≤ depth (4*X) := Nat.succ_pos _
  have hl := loss_pos (4*X)
  have hH : 0 < 4*(depth (4*X):ℝ)*loss (4*X) := by positivity
  have hf := saved_key hH hT' hd hd' hbudget
  have hv := hb.five.narrow.flat.product.block.2.1
  have hM : 0 < (length s:ℝ) := Nat.cast_pos.mpr (length_pos s)
  exact sample_budget (by positivity) hH (by positivity) (by unfold S; positivity)
    (by positivity) hM (sum_nonneg fun _ _ => sq_nonneg _) hf he (test_bins hψ hm hb hT hd hD a b ha hu)

/-- The fine-grid form of (11), at the original height and product length. -/
theorem slice_energy (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (hb : SliceBlock ψ X δ t J V P j s i l k c)
    (hprime : 2*(X:ℝ)^(3/8:ℝ) < (2:ℝ)^c.2 * width s l)
    (hT : 1 + Real.log (4*(X:ℝ)) ≤ T) (hd : 1 ≤ D)
    (hD : ∀ n ∈ Icc 1 (4*X), (n.divisors.card:ℝ) ≤ D)
    (hbudget : 4*(depth (4*X):ℝ)*loss (4*X)*screenCost T (T^2*D^80) D D (depth (4*X)) 3 ≤ F) :
    let S := (2:ℕ)^c.2
    let K := ⌈1024 * (4*(X:ℝ)/S)⌉₊
    (J.card:ℝ)^2 * V^2 * (S:ℝ)^2 / (32*1024*F^2*2^80*(4*(X:ℝ))*length s) ≤
      energy (table J S) (bin X K t) K :=
  prime_energy hψ hm hx hb (prime_flag hb hprime) hT hd hD hbudget

end Goldbach19.Sample
