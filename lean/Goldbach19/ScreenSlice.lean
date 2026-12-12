import Goldbach19.ScreenRectangle
import Goldbach19.ScreenShort
import Goldbach19.ScreenLong
import Goldbach19.ScreenSelect

/-! # A single screened test at the original product length -/

namespace Goldbach19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Collision SliceScreen

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j k : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {c : Bool × ℕ}

set_option maxRecDepth 4096 in
/-- The two complementary window keys avoid a subtraction of endpoints.
Only a possible split logarithm costs a second signed sum. -/
theorem screen_slice {T D : ℝ} (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (hb : SliceBlock ψ X δ t J V P j s i l k c)
    (hT : 1 + Real.log (4*(X:ℝ)) ≤ T)
    (hD : ∀ n ∈ Icc 1 (4*X), (n.divisors.card:ℝ) ≤ D) :
    Nonempty (ScreenData X t J V (2^c.2*width s l) (length s) T D) := by
  obtain ⟨a,b,ha,hb',he⟩ := select_test hx hb (test ψ X t J s i l (2^k) c)
    (slice_pairing_eq hψ hx hb)
  obtain ⟨hs,hp,hf,ha',hq⟩ := short_estimates hb hT hD a ha
  obtain ⟨hl,hg,hb''⟩ := long_estimates hb hT hD b hb'
  obtain ⟨hz,_,h3,h4⟩ := long_limits hb
  have hw : 0 < 2^c.2*width s l := Nat.mul_pos (by positivity) (width_pos _ _)
  have hd : 0 ≤ D := (Nat.cast_nonneg _).trans (hD 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩))
  refine ⟨{
    S := shortLabels J (xs (2^k) (width s i) c) (width s l)
    E := longLabels X (ys (2^k) (width s i) c) (longEnd X (length s) (2^c.2*width s l))
    U := Icc 1 (4*(2^c.2*width s l))
    Z := longEnd X (length s) (2^c.2*width s l)
    p := pairKey
    f := longKey
    a := shortCoeff ψ X j t l a
    b := longCoeff s i l b
    cuts := keys (4*X) (width s i) c
    q := shortKey
    v := fun m => smooth ψ X (longKey m)
    hlen := rfl
    hW := by exact_mod_cast hw
    hM := Nat.cast_pos.mpr (length_pos _)
    hz := by exact_mod_cast hz
    h1 := by exact_mod_cast hb.size
    h2 := by exact_mod_cast hb.five.narrow.flat.product.upper.le
    h3 := by exact_mod_cast h3
    h4 := by exact_mod_cast h4
    hs := hs
    hd := hd
    hp := hp
    hD := hf
    hf := hl
    hG := hg
    ha := ha'
    hb := hb''
    hk := ?_
    hq := hq
    hw := fun m => smooth_bounds hψ hm X (longKey m)
    he := he }⟩
  intro r hr u hu
  obtain ⟨hu1,hu2,_⟩ := xs_bounds hb (mem_product.mp (mem_product.mp hu).2).1
  exact (keys_le (u:=u) hu1 hu2 hr).trans_lt (Nat.lt_pow_succ_log_self (by decide) _)

end Goldbach19.Boxes
