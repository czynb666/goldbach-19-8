import Goldbach19.ScreenAtom
import Goldbach19.ScreenFibres

/-! # Support, multiplicities and coefficients of the long labels -/

namespace Goldbach19.Boxes.SliceScreen

open Finset

variable {ψ : ℝ → ℝ} {X j k : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {c : Bool × ℕ} {T D : ℝ}

theorem long_estimates (hb : SliceBlock ψ X δ t J V P j s i l k c)
    (hT : 1 + Real.log (4*(X:ℝ)) ≤ T)
    (hD : ∀ n ∈ Icc 1 (4*X), (n.divisors.card:ℝ) ≤ D)
    (b : ℕ → ℂ) (hb' : ∀ y : ℕ, 1 ≤ y → y ≤ 4*X → ‖b y‖ ≤ 1 + Real.log (4*(X:ℝ))) :
    let Z := longEnd X (length s) (2^c.2*width s l)
    let E := longLabels X (ys (2^k) (width s i) c) Z
    (∀ m ∈ E, 0 < longKey m ∧ (longKey m:ℝ) ≤ (Z:ℝ)) ∧
    (∀ n ∈ E.image longKey, ((E.filter fun m => longKey m = n).card:ℝ) ≤ D) ∧
    (∀ m ∈ E, ‖longCoeff s i l b m‖ ≤ T^2*D^80) := by
  intro Z E
  have hkey (m : LongLabel) (hm : m ∈ E) : 0 < longKey m ∧ longKey m ≤ Z := by
    obtain ⟨hp,hz⟩ := mem_filter.mp hm
    obtain ⟨hy,hn⟩ := mem_product.mp hp
    exact ⟨Nat.mul_pos (ys_bounds hb hy).1 (mem_Icc.mp hn).1,hz⟩
  refine ⟨fun m hm => ⟨(hkey m hm).1,Nat.cast_le.mpr (hkey m hm).2⟩,?_,?_⟩
  · intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    obtain ⟨hp,hz⟩ := hkey m hm
    exact (Nat.cast_le.mpr (screen_long_fibre E _ hp)).trans
      (hD _ (mem_Icc.mpr ⟨hp,hz.trans (long_limits hb).2.1⟩))
  · intro m hm
    obtain ⟨hy,hn⟩ := mem_product.mp (mem_filter.mp hm).1
    obtain ⟨hy1,hy2,_⟩ := ys_bounds hb hy
    have hbt := (hb' _ hy1 hy2).trans hT
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
    have h1 : 1 ≤ (m.2:ℝ) := by exact_mod_cast hn1
    have h2 : (m.2:ℝ) ≤ 4*(X:ℝ) := by exact_mod_cast hn2
    have hlog : 1 + Real.log m.2 ≤ T :=
      (add_le_add le_rfl (Real.log_le_log (zero_lt_one.trans_le h1) h2)).trans hT
    have hd := pow_le_pow_left₀ (Nat.cast_nonneg _) (hD _ hn) 80
    have hr := screen_side_bound s ({i,l} : Finset (Part j))ᶜ hb.five.narrow.flat.product.order hn1
    rw [longCoeff,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ T * (D^80 * T) := mul_le_mul hbt (hr.trans (mul_le_mul hd hlog
        (add_nonneg zero_le_one (Real.log_nonneg h1)) (by positivity)))
        (abs_nonneg _) ((norm_nonneg _).trans hbt)
      _ = T^2*D^80 := by ring

end Goldbach19.Boxes.SliceScreen
