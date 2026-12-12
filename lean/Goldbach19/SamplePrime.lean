import Goldbach19.SampleTable
import Goldbach19.SliceBlock

/-! # Reindex the last-prime slice before taking absolute values

The two long variables are the prefix preceding the final prime and the
unchanged complementary convolution. The prime runs over the whole band.
-/

namespace Goldbach19.Sample

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Boxes PrimeCut

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j k K A : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {c : Bool × ℕ}

theorem prime_flag (hb : SliceBlock ψ X δ t J V P j s i l k c)
    (h : 2*(X:ℝ)^(3/8:ℝ) < (2:ℝ)^c.2 * width s l) : c.1 = true := by
  obtain ⟨z,hz⟩ := hb.support
  have he := (hb.prime h z hz).1
  rw [← (mem_filter.mp hz).2]
  simp [sliceKey,he]

theorem prime_rect (hk : 1 < K) (ha : K^2 < A) (hc : c.1 = true) (w : ℕ → ℂ) :
    (∑ z ∈ slice K (atomBand A) c, w (shortPart z * longPart z)) =
      ∑ u ∈ Ico 1 K, ∑ p ∈ band (2^c.2), if p*u ∈ atomBand A then w (p*u) else 0 := by
  have hlast (z : Tag) (hz : z ∈ slice K (atomBand A) c) : z.2.2 = 1 := by
    rw [← (mem_filter.mp hz).2] at hc
    simpa [sliceKey] using hc
  have high (a : ℕ) (h : a ∈ atomBand A) : K^2 < a := ha.trans_le (mem_Ico.mp h).1
  calc
    _ = ∑ b ∈ Ico 1 K ×ˢ band (2^c.2) with b.2*b.1 ∈ atomBand A, w (b.2*b.1) := by
      refine sum_bij (fun z _ => (z.1,z.2.1)) ?_ ?_ ?_ ?_
      · intro z hz
        obtain ⟨ho,hs,_,_,hl,hu⟩ := member_window hk ha hz
        have he := hlast z hz
        rw [he] at hs
        obtain ⟨hprod,hj,hjk,hp⟩ := (stop_last hk (high _ ho)).mp hs
        simp only [shortPart,he,ite_true] at hl hu
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨hj,hjk⟩,
          mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,hu⟩,hp⟩⟩,?_⟩
        change z.2.1 * z.1 ∈ atomBand A
        rwa [mul_comm,hprod]
      · intro z hz u hu he
        exact Prod.ext (Prod.ext_iff.mp he).1 (Prod.ext (Prod.ext_iff.mp he).2
          ((hlast z hz).trans (hlast u hu).symm))
      · rintro ⟨u,p⟩ h
        obtain ⟨hup,hm⟩ := mem_filter.mp h
        obtain ⟨hu,hp⟩ := mem_product.mp hup
        obtain ⟨hj,hjk⟩ := mem_Ico.mp hu
        obtain ⟨hpu,hprime⟩ := mem_filter.mp hp
        obtain ⟨hl,hr⟩ := mem_Ico.mp hpu
        have hlog : Nat.log 2 p = c.2 := Nat.log_eq_of_pow_le_of_lt_pow hl
          (by rw [pow_succ,mul_comm]; exact hr)
        have he : original (u,p,1) = p*u := by simp [original,mul_comm]
        refine ⟨(u,p,1),mem_filter.mpr ⟨(mem_records hk high _).mpr ?_,?_⟩,rfl⟩
        · rw [he]
          exact ⟨hm,(stop_last hk (high _ hm)).mpr ⟨mul_comm u p,hj,hjk,hprime⟩⟩
        · exact Prod.ext (by simp [sliceKey,hc]) (by simp [sliceKey,shortPart,hlog])
      · intro z hz
        simp [shortPart,longPart,hlast z hz]
    _ = _ := by rw [sum_filter,sum_product]

def freq (b : ℕ × ℕ) : ℕ := b.1 * b.2

def longTable (X K S M : ℕ) : Finset (ℕ × ℕ) :=
  (Ico 1 K ×ˢ Icc 1 (4*X)).filter fun b => freq b * S ≤ min (4*X) (2^81*M)

private theorem drop_outside (hψ : Cutoff ψ) (hx : 0 < X)
    (hb : SliceBlock ψ X δ t J V P j s i l k c)
    (b : ℕ × ℕ) (hout : ¬ freq b * 2^c.2 ≤ min (4*X) (2^81*length s))
    (p : ℕ) (hp : p ∈ band (2^c.2)) (hw : p*b.1 ∈ atomBand (width s i)) :
    (rest s i b.2:ℂ) * ((atom (4*X) j i (p*b.1):ℂ) *
      testWeight ψ X t J (p*b.1*b.2)) = 0 := by
  by_cases h : rest s i b.2 = 0
  · simp [h]
  have hs : b.2 * width s i ≤ 2^80 * length s :=
    rest_support s i hb.five.narrow.flat.product.order h
  have hh : freq b * 2^c.2 ≤ p*b.1*b.2 := by
    unfold freq
    rw [mul_comm (b.1*b.2), ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (mem_Ico.mp (mem_filter.mp hp).1).1)
  have hM : p*b.1*b.2 ≤ 2^81 * length s := by
    calc
      _ ≤ 2*width s i*b.2 := Nat.mul_le_mul_right _ (mem_Ico.mp hw).2.le
      _ = 2*(b.2*width s i) := by ring
      _ ≤ 2*(2^80*length s) := Nat.mul_le_mul_left _ hs
      _ = _ := by ring
  have hY : 4*X < p*b.1*b.2 := lt_of_not_ge fun hu => hout (hh.trans (le_min hu hM))
  have hy : 4*(X:ℝ) ≤ (p*b.1*b.2:ℕ) := by exact_mod_cast hY.le
  rw [testWeight,weights,ite_eq_right (show p*b.1*b.2 ≠ 0 by omega),
    hψ.zero _ ((one_le_div (by positivity : 0 < 4*(X:ℝ))).mpr hy)]
  simp only [Complex.ofReal_zero,zero_mul,mul_zero]

theorem prime_pairing_rect (hψ : Cutoff ψ) (hx : 0 < X)
    (hb : SliceBlock ψ X δ t J V P j s i l k c) (hc : c.1 = true) :
    slicePairing ψ X t J s i (2^k) c =
      ∑ b ∈ longTable X (2^k) (2^c.2) (length s), ∑ p ∈ band (2^c.2),
        if p*b.1 ∈ atomBand (width s i) then
          (rest s i b.2:ℂ) * ((atom (4*X) j i (p*b.1):ℂ) *
            testWeight ψ X t J (p*b.1*b.2)) else 0 := by
  rw [slicePairing,prime_rect hb.start hb.below hc]
  let R := Ico 1 (2^k) ×ˢ Icc 1 (4*X)
  let f (b : ℕ × ℕ) (p : ℕ) := if p*b.1 ∈ atomBand (width s i) then
    (rest s i b.2:ℂ) * ((atom (4*X) j i (p*b.1):ℂ) * testWeight ψ X t J (p*b.1*b.2)) else 0
  calc
    _ = ∑ b ∈ R, ∑ p ∈ band (2^c.2), f b p := by
      rw [sum_product]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm (s:=Icc 1 (4*X))]
      refine sum_congr rfl fun p _ => ?_
      by_cases h : p*u ∈ atomBand (width s i) <;> simp [f,h,atomContribution]
    _ = _ := by
      symm
      apply sum_subset (filter_subset _ _)
      intro b hb' hmiss
      have hnot : ¬ freq b * 2^c.2 ≤ min (4*X) (2^81*length s) :=
        fun h => hmiss (mem_filter.mpr ⟨hb',h⟩)
      refine sum_eq_zero fun p hp => ?_
      split
      next hw => exact drop_outside hψ hx hb b hnot p hp hw
      · rfl

end Goldbach19.Sample
