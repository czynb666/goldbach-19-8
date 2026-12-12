import Goldbach19.ScreenAtom
import Goldbach19.ScreenTags
import Goldbach19.WindowKeys

/-! # Exact screened sums for the original signed pairing on a fixed slice -/

namespace Goldbach19.Boxes.SliceScreen

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset PrimeCut Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j k : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {c : Bool × ℕ}

/-- In the last-prime class the order condition is automatic. Keeping a
zero key in that case gives both classes the same cost. -/
def keys (Y A : ℕ) (c : Bool × ℕ) : List ((ShortLabel → ℕ) × (LongLabel → ℕ)) :=
  ((fun u => if c.1 then 0 else endKey u.2.1), fun m => m.1.minFac + 1) ::
    windowKeys Y A (fun u => u.2.1) Prod.fst

theorem keys_le {Y A : ℕ} {u : ShortLabel} (hu : 0 < u.2.1) (hx : u.2.1 ≤ Y)
    {r : (ShortLabel → ℕ) × (LongLabel → ℕ)} (hr : r ∈ keys Y A c) : r.1 u ≤ Y := by
  rcases List.mem_cons.mp hr with rfl|hr
  · change (if c.1 then 0 else endKey u.2.1) ≤ Y
    split
    · exact Nat.zero_le _
    exact (endKey_le hu).trans hx
  exact windowKeys_le (s:=u) (x:=fun w : ShortLabel => w.2.1) hx hr

private theorem keys_apply {Y A : ℕ} {u : ShortLabel} {m : LongLabel}
    (g : LongLabel → ShortLabel → ℂ) (hA : 0 < A) (hx : u.2.1 ≤ Y) (hy : 0 < m.1) :
    screened g (keys Y A c) m u =
      if u.2.1*m.1 ∈ atomBand A ∧ (c.1 = true ∨ endKey u.2.1 ≤ m.1.minFac)
      then g m u else 0 := by
  unfold keys
  rw [screened_window_head (x:=fun w : ShortLabel => w.2.1) (s:=u)
    (y:=Prod.fst) (m:=m) hA hx hy]
  by_cases h : c.1 = true <;> simp [h,atomBand]

noncomputable def test (ψ : ℝ → ℝ) (X : ℕ) (t : AddCircle (1:ℝ)) (J : Finset ℕ)
    (s : Shape (4*X) j) (i l : Part j) (K : ℕ) (c : Bool × ℕ) (a b : ℕ → ℂ) : ℂ :=
  screenedSum (shortLabels J (xs K (width s i) c) (width s l))
    (longLabels X (ys K (width s i) c) (longEnd X (length s) (2^c.2*width s l)))
    X t pairKey longKey (shortCoeff ψ X j t l a) (longCoeff s i l b) (keys (4*X) (width s i) c)
    shortKey (fun m => smooth ψ X (longKey m))

private noncomputable def raw (ψ : ℝ → ℝ) (X : ℕ) (t : AddCircle (1:ℝ)) (J : Finset ℕ)
    (s : Shape (4*X) j) (i l : Part j) (K : ℕ) (c : Bool × ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑ y ∈ ys K (width s i) c, ∑ x ∈ xs K (width s i) c,
    ∑ n ∈ Icc 1 (4*X), ∑ z ∈ atomBand (width s l),
      if x*y ∈ atomBand (width s i) ∧ (c.1 = true ∨ endKey x ≤ y.minFac) then
        term ψ X t J s i l x y n z (a x * b y) else 0

set_option maxRecDepth 4096 in
private theorem raw_eq_test (hψ : Cutoff ψ) (hx : 0 < X)
    (hb : SliceBlock ψ X δ t J V P j s i l k c) (a b : ℕ → ℂ) :
    raw ψ X t J s i l (2^k) c a b = test ψ X t J s i l (2^k) c a b := by
  unfold raw test screenedSum longLabels
  rw [sum_filter,sum_product]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  by_cases h : y*n ≤ longEnd X (length s) (2^c.2*width s l)
  · rw [ite_eq_left h,shortLabels,sum_product_right,mul_sum,sum_product]
    refine sum_congr rfl fun x hu => ?_
    refine sum_congr rfl fun z hz => ?_
    have hp : 0 < x*z*(y*n) := Nat.mul_pos
      (Nat.mul_pos (xs_bounds hb hu).1 ((width_pos s l).trans_le (mem_Ico.mp hz).1))
      (Nat.mul_pos (ys_bounds hb hy).1 (mem_Icc.mp hn).1)
    rw [term_phase a b hp,mul_sum]
    by_cases hxy : x*y ∈ atomBand (width s i) ∧ (c.1 = true ∨ endKey x ≤ y.minFac)
    · rw [ite_eq_left hxy]
      refine sum_congr rfl fun r _ => ?_
      rw [keys_apply (u:=(r,x,z)) (m:=(y,n)) _ (width_pos s i)
        (xs_bounds hb hu).2.1 (ys_bounds hb hy).1,ite_eq_left hxy]
    rw [ite_eq_right hxy]
    symm
    refine sum_eq_zero fun r _ => ?_
    rw [keys_apply (u:=(r,x,z)) (m:=(y,n)) _ (width_pos s i)
      (xs_bounds hb hu).2.1 (ys_bounds hb hy).1,ite_eq_right hxy,mul_zero,mul_zero]
  rw [ite_eq_right h]
  refine sum_eq_zero fun x hu => sum_eq_zero fun z hz => ?_
  rw [term_zero hψ hx hb hu hy hz h,ite_self]

set_option maxRecDepth 4096 in
/-- Select the class and dyadic level once, before decomposing the signed
weight. No individual observation or residual convolution is resampled. -/
theorem slice_pairing_eq (hψ : Cutoff ψ) (hx : 0 < X)
    (hb : SliceBlock ψ X δ t J V P j s i l k c) (a b : Bool → ℕ → ℂ)
    (h : ∀ x y : ℕ, 0 < x → 0 < y → (atom (4*X) j i (x*y):ℂ) =
      a false x * b false y + a true x * b true y) :
    slicePairing ψ X t J s i (2^k) c =
      test ψ X t J s i l (2^k) c (a false) (b false) +
      test ψ X t J s i l (2^k) c (a true) (b true) := by
  apply (slice_rect (c:=c) hb.start hb.below
    (fun x y => atomContribution s i (testWeight ψ X t J) (x*y))).trans
  rw [← raw_eq_test hψ hx hb,← raw_eq_test hψ hx hb]
  unfold raw
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x hu => ?_
  have hu' := (xs_bounds hb hu).1
  have hy' := (ys_bounds hb hy).1
  rw [atom_rectangle hψ hx hb.distinct (Nat.mul_pos hu' hy'),h x y hu' hy',← sum_add_distrib]
  by_cases hxy : x*y ∈ atomBand (width s i) ∧ (c.1 = true ∨ endKey x ≤ y.minFac)
  · simp only [ite_eq_left hxy,term,mul_add,add_mul,sum_add_distrib]
  simp only [ite_eq_right hxy,sum_const_zero,add_zero]

end Goldbach19.Boxes.SliceScreen
