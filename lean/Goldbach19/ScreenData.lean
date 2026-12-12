import Goldbach19.SliceBlock
import Goldbach19.LabelTest

/-! # Labels and scales of a single dyadic slice -/

namespace Goldbach19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset PrimeCut Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

abbrev ShortLabel := ℕ × ℕ × ℕ
abbrev LongLabel := ℕ × ℕ

/-- A complete signed test on the given observations. The height and the
original product length are unchanged. -/
structure ScreenData (X : ℕ) (t : AddCircle (1:ℝ)) (J : Finset ℕ) (V : ℝ)
    (W M : ℕ) (T D : ℝ) where
  S : Finset ShortLabel
  E : Finset LongLabel
  U : Finset ℕ
  Z : ℝ
  p : ShortLabel → ℕ × ℕ
  f : LongLabel → ℕ
  a : ShortLabel → ℂ
  b : LongLabel → ℂ
  cuts : List ((ShortLabel → ℕ) × (LongLabel → ℕ))
  q : ShortLabel → ℕ
  v : LongLabel → ℕ → ℝ
  hlen : cuts.length = 3
  hW : 1 ≤ (W:ℝ)
  hM : 0 < (M:ℝ)
  hz : 1 ≤ Z
  h1 : (M:ℝ) ≤ (W:ℝ)^4
  h2 : (M:ℝ) ≤ 4*(X:ℝ)
  h3 : Z*W ≤ 2^80*(M:ℝ)
  h4 : Z*W ≤ 4*(X:ℝ)
  hs : ∀ u ∈ U, 0 < u ∧ (u:ℝ) ≤ 2^80*(W:ℝ)
  hd : 0 ≤ D
  hp : ∀ s ∈ S, p s ∈ J ×ˢ U
  hD : ∀ w ∈ J ×ˢ U, ((S.filter fun s => p s = w).card:ℝ) ≤ D
  hf : ∀ m ∈ E, 0 < f m ∧ (f m:ℝ) ≤ Z
  hG : ∀ n ∈ E.image f, ((E.filter fun m => f m = n).card:ℝ) ≤ D
  ha : ∀ s ∈ S, ‖a s‖ ≤ T
  hb : ∀ m ∈ E, ‖b m‖ ≤ T^2*D^80
  hk : ∀ r ∈ cuts, ∀ s ∈ S, r.1 s < 2^depth (4*X)
  hq : ∀ s ∈ S, q s < 2^depth (4*X)
  hw : ∀ m, Antitone (v m) ∧ (∀ n, 0 ≤ v m n) ∧ (∀ n, v m n ≤ 1)
  he : (J.card:ℝ)*V ≤ 4*(depth (4*X):ℝ)*loss (4*X)*‖screenedSum S E X t p f a b cuts q v‖

namespace SliceScreen

variable {ψ : ℝ → ℝ} {X j k : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {c : Bool × ℕ}

noncomputable def xs (K A : ℕ) (c : Bool × ℕ) : Finset ℕ :=
  (slice K (atomBand A) c).image shortPart

noncomputable def ys (K A : ℕ) (c : Bool × ℕ) : Finset ℕ :=
  (slice K (atomBand A) c).image longPart

def longEnd (X M W : ℕ) : ℕ := min (4*X) (2^80*M) / W

def shortLabels (J U : Finset ℕ) (L : ℕ) : Finset ShortLabel := J ×ˢ U ×ˢ atomBand L

def longLabels (X : ℕ) (R : Finset ℕ) (Z : ℕ) : Finset LongLabel :=
  (R ×ˢ Icc 1 (4*X)).filter fun m => m.1*m.2 ≤ Z

def shortKey (u : ShortLabel) : ℕ := u.2.1*u.2.2

def pairKey (u : ShortLabel) : ℕ × ℕ := (u.1,shortKey u)

def longKey (m : LongLabel) : ℕ := m.1*m.2

theorem xs_bounds (hb : SliceBlock ψ X δ t J V P j s i l k c)
    {x : ℕ} (hx : x ∈ xs (2^k) (width s i) c) :
    0 < x ∧ x ≤ 4*X ∧ 2^c.2 ≤ x ∧ x < 2*2^c.2 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨_,_,h1,h2,h3,h4⟩ := member_window hb.start hb.below hz
  exact ⟨(by positivity : 0 < (2:ℕ)^k).trans_le h1,h2.le.trans hb.inside,h3,h4⟩

theorem ys_bounds (hb : SliceBlock ψ X δ t J V P j s i l k c)
    {y : ℕ} (hy : y ∈ ys (2^k) (width s i) c) :
    0 < y ∧ y ≤ 4*X ∧ 2^c.2*y ≤ 2*width s i := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  obtain ⟨ho,hs,_,_,hx,_⟩ := member_window hb.start hb.below hz
  have hy : 0 < longPart z := by
    unfold longPart
    split
    · exact hs.2.1
    · exact hs.2.2.2.1
  have h := (Nat.mul_le_mul_right (longPart z) hx).trans
    ((recover z).le.trans (mem_Ico.mp ho).2.le)
  exact ⟨hy,(Nat.le_mul_of_pos_left _ (by positivity)).trans (h.trans hb.inside),h⟩

/-- The full short rectangle fits without any further truncation: the next
width contributes four powers to the original product. -/
theorem short_width (hb : SliceBlock ψ X δ t J V P j s i l k c) :
    4*(2^c.2*width s l) ≤ length s := by
  have h2 : 2 ≤ width s l := by
    have h := hb.start.trans_le (hb.lower.trans (hb.upper.trans hb.ordered))
    exact h
  calc
    _ = 2^c.2 * (4 * width s l) := by ring
    _ ≤ width s i * ((width s l)^3 * width s l) := Nat.mul_le_mul hb.upper
      (Nat.mul_le_mul_right _ ((by decide : 4 ≤ (2:ℕ)^3).trans (Nat.pow_le_pow_left h2 3)))
    _ = width s i * (width s l)^4 := by ring
    _ ≤ _ := hb.product

theorem short_bounds (hb : SliceBlock ψ X δ t J V P j s i l k c)
    {x z : ℕ} (hx : x ∈ xs (2^k) (width s i) c) (hz : z ∈ atomBand (width s l)) :
    2^c.2*width s l ≤ x*z ∧ x*z ≤ 4*(2^c.2*width s l) ∧ x*z ≤ 4*X := by
  obtain ⟨_,_,hx1,hx2⟩ := xs_bounds hb hx
  obtain ⟨hz1,hz2⟩ := mem_Ico.mp hz
  have h : x*z ≤ 4*(2^c.2*width s l) := (Nat.mul_le_mul hx2.le hz2.le).trans_eq (by ring)
  exact ⟨Nat.mul_le_mul hx1 hz1,h,h.trans ((short_width hb).trans hb.five.narrow.flat.product.upper.le)⟩

theorem long_limits (hb : SliceBlock ψ X δ t J V P j s i l k c) :
    let W := 2^c.2*width s l
    let Z := longEnd X (length s) W
    1 ≤ Z ∧ Z ≤ 4*X ∧ Z*W ≤ 2^80*length s ∧ Z*W ≤ 4*X := by
  let W := 2^c.2*width s l
  have hw : 0 < W := Nat.mul_pos (by positivity) (width_pos _ _)
  have hM : W ≤ length s := (Nat.le_mul_of_pos_left _ (by decide)).trans (short_width hb)
  have hu := hb.five.narrow.flat.product.upper.le
  have h : W ≤ min (4*X) (2^80*length s) := le_min (hM.trans hu)
    (hM.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have hl := Nat.div_mul_le_self (min (4*X) (2^80*length s)) W
  exact ⟨(Nat.le_div_iff_mul_le hw).mpr (by simpa only [one_mul] using h),
    (Nat.div_le_self _ _).trans (min_le_left _ _),hl.trans (min_le_right _ _),
    hl.trans (min_le_left _ _)⟩

end SliceScreen

end Goldbach19.Boxes
