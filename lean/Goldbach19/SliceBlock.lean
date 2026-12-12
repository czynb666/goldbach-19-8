import Goldbach19.FivePrefix

/-! # A selected common slice with two short factors

Write `A,D` for the two smallest widths among the five large factors.
The first is split at the threshold `2^k`. The retained short factor has
dyadic width `2^c.2`, while the remaining factor is still summed. -/

namespace Goldbach19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset PrimeCut

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j}

structure SliceBlock (ψ : ℝ → ℝ) (X : ℕ) (δ : ℝ) (t : AddCircle (1:ℝ))
    (J : Finset ℕ) (V P : ℝ) (j : ℕ) (s : Shape (4*X) j)
    (i l : Part j) (k : ℕ) (c : Bool × ℕ) : Prop where
  five : FiveBlock ψ X δ t J V P j s
  left : i ∈ bigAtoms s
  right : l ∈ bigAtoms s
  distinct : i ≠ l
  ordered : width s i ≤ width s l
  product : width s i * (width s l)^4 ≤ length s
  inside : 2*width s i ≤ 4*X
  start : 1 < (2:ℕ)^k
  below : ((2:ℕ)^k)^2 < width s i
  depth_bound : c.2 < depth (4*X)
  support : (slice (2^k) (atomBand (width s i)) c).Nonempty
  lower : (2:ℕ)^k ≤ 2^c.2
  upper : 2^c.2 ≤ width s i
  divides : 2^c.2 ∣ width s i
  size : length s ≤ (2^c.2*width s l)^4
  large : (J.card:ℝ)*V ≤ 2*(depth (4*X):ℝ)*loss (4*X)*‖slicePairing ψ X t J s i (2^k) c‖
  prime : 2*(X:ℝ)^(3/8:ℝ) < (2:ℝ)^c.2 * width s l →
    ∀ z ∈ slice (2^k) (atomBand (width s i)) c,
      z.2.2 = 1 ∧ shortPart z = z.2.1 ∧ z.2.1.Prime ∧
      longPart z = z.1 ∧ 0 < z.1 ∧ z.1 < 2^k ∧ 2^k < z.2.1

set_option maxRecDepth 4096 in
theorem select_five_slice (hψ : Cutoff ψ) (hx : 0 < X) (hy : 2^48 ≤ 4*(X:ℝ))
    (hb : FiveBlock ψ X δ t J V P j s) :
    ∃ i l k c, SliceBlock ψ X δ t J V P j s i l k c := by
  obtain ⟨i,hi,l,hl,hne,had,hsize,h2,k,hk,ha,hm,hscale⟩ := choose_prefix hx hy hb
  obtain ⟨c,hc,hs,hlarge⟩ := product_slice hψ hx hb.narrow.flat.product i hk ha h2
  obtain ⟨hlow,hup,hdvd⟩ := slice_width (a:=level s i) hk ha hs
  have hW := hm.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right (width s l) hlow) 4)
  refine ⟨i,l,k,c,hb,hi,hl,hne,had,hsize,h2,hk,ha,hc,hs,hlow,hup,hdvd,hW,hlarge,?_⟩
  intro h z hz
  apply large_slice_prime (D:=width s l) hx hk ha hz _ h
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hscale

end Goldbach19.Boxes
