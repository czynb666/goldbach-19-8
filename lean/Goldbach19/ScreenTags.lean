import Goldbach19.SliceWidths

/-! # A screened rectangle for a dyadic slice of prime cuts -/

namespace Goldbach19.PrimeCut

open Boxes Finset

/-- Largest prime divisor, with value zero when there is none. -/
def endKey (x : ℕ) : ℕ := x.primeFactors.sup id

theorem endKey_le {x : ℕ} (hx : 0 < x) : endKey x ≤ x :=
  Finset.sup_le fun _ hp => Nat.le_of_dvd hx (Nat.mem_primeFactors.mp hp).2.1

private theorem endKey_prefix {d p : ℕ} (hd : 0 < d) (hp : p.Prime)
    (hpre : ∀ q : ℕ, q.Prime → q ∣ d → q ≤ p) : endKey (d*p) = p := by
  apply le_antisymm
  · refine Finset.sup_le fun q hq => ?_
    obtain ⟨hq,hdiv,_⟩ := Nat.mem_primeFactors.mp hq
    rcases hq.dvd_mul.mp hdiv with h | h
    · exact hpre q hq h
    · exact Nat.le_of_dvd hp.pos h
  · exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr
      ⟨hp,dvd_mul_left p d,(Nat.mul_pos hd hp.pos).ne'⟩)

variable {K A : ℕ} {c : Bool × ℕ} {z u : Tag}

private theorem last_iff (hz : z ∈ slice K (atomBand A) c) : c.1 = true ↔ z.2.2 = 1 := by
  rw [← (mem_filter.mp hz).2]
  simp [sliceKey]

private theorem passes_screen (hk : 1 < K) (ha : K^2 < A) (hz : z ∈ slice K (atomBand A) c) :
    shortPart z * longPart z ∈ atomBand A ∧
      (c.1 = true ∨ endKey (shortPart z) ≤ (longPart z).minFac) := by
  obtain ⟨ho,hs,_⟩ := member_window hk ha hz
  rw [recover]
  refine ⟨ho,?_⟩
  rcases eq_or_lt_of_le (show 1 ≤ z.2.2 from hs.2.2.2.1) with h | h
  · exact Or.inl ((last_iff hz).mpr h.symm)
  obtain ⟨_,hd,hp,_,_,hpre,hmin⟩ := (stop_internal h).mp hs
  right
  simpa only [shortPart,longPart,ite_eq_right h.ne',endKey_prefix hd hp hpre] using hmin

/-- Recombine the short part of one record with the long part of another.
The flag is common to the slice and the dyadic level follows the short part. -/
private theorem join_parts (hk : 1 < K) (ha : K^2 < A)
    (hz : z ∈ slice K (atomBand A) c) (hu : u ∈ slice K (atomBand A) c)
    (hm : shortPart z * longPart u ∈ atomBand A)
    (hf : c.1 = true ∨ endKey (shortPart z) ≤ (longPart u).minFac) :
    ∃ v ∈ slice K (atomBand A) c, (shortPart v,longPart v) = (shortPart z,longPart u) := by
  have high (m : ℕ) (h : m ∈ atomBand A) : K^2 < m := ha.trans_le (mem_Ico.mp h).1
  have keep (v : Tag) (hs : Stop K (shortPart z * longPart u) v.1 v.2.1 v.2.2)
      (he : sliceKey v = sliceKey z) : v ∈ slice K (atomBand A) c := by
    refine mem_filter.mpr ⟨(mem_records hk high v).mpr ?_,he.trans (mem_filter.mp hz).2⟩
    rw [show original v = shortPart z * longPart u from hs.1]
    exact ⟨hm,hs⟩
  obtain ⟨hzo,hzs,_⟩ := member_window hk ha hz
  obtain ⟨huo,hus,_⟩ := member_window hk ha hu
  by_cases hc : c.1 = true
  · have hz1 := (last_iff hz).mp hc
    have hu1 := (last_iff hu).mp hc
    rw [hz1] at hzs
    rw [hu1] at hus
    obtain ⟨_,_,_,hp⟩ := (stop_last hk (high _ hzo)).mp hzs
    obtain ⟨_,hj,hjk,_⟩ := (stop_last hk (high _ huo)).mp hus
    refine ⟨(u.1,z.2.1,1),keep _ ?_ ?_,?_⟩
    · refine (stop_last hk (high _ hm)).mpr ⟨?_,hj,hjk,hp⟩
      simp [shortPart,longPart,hz1,hu1,mul_comm]
    · simp [sliceKey,shortPart,hz1]
    · simp [shortPart,longPart,hz1,hu1]
  · have hb : 1 < z.2.2 := lt_of_le_of_ne hzs.2.2.2.1 (Ne.symm (mt (last_iff hz).mpr hc))
    have ht : 1 < u.2.2 := lt_of_le_of_ne hus.2.2.2.1 (Ne.symm (mt (last_iff hu).mpr hc))
    obtain ⟨_,hd,hp,hdk,hkd,hpre,_⟩ := (stop_internal hb).mp hzs
    refine ⟨(z.1,z.2.1,u.2.2),keep _ ?_ ?_,?_⟩
    · refine (stop_internal ht).mpr ⟨?_,hd,hp,hdk,hkd,hpre,?_⟩
      · simp [shortPart,longPart,hb.ne',ht.ne']
      · simpa only [shortPart,longPart,ite_eq_right hb.ne',ite_eq_right ht.ne',
          endKey_prefix hd hp hpre] using hf.resolve_left hc
    · simp [sliceKey,shortPart,hb.ne',ht.ne']
    · simp [shortPart,longPart,hb.ne',ht.ne']

theorem slice_rect (hk : 1 < K) (ha : K^2 < A) (w : ℕ → ℕ → ℂ) :
    let R := slice K (atomBand A) c
    (∑ z ∈ R, w (shortPart z) (longPart z)) =
      ∑ y ∈ R.image longPart, ∑ x ∈ R.image shortPart,
        if x*y ∈ atomBand A ∧ (c.1 = true ∨ endKey x ≤ y.minFac) then w x y else 0 := by
  intro R
  have canonical (v : Tag) (hv : v ∈ R) : ofAtom K (shortPart v * longPart v) = v := by
    rw [recover]
    obtain ⟨m,hm,rfl⟩ := mem_image.mp (mem_filter.mp hv).1
    rw [original_ofAtom hk (ha.trans_le (mem_Ico.mp hm).1)]
  calc
    _ = ∑ p ∈ R.image shortPart ×ˢ R.image longPart with
          p.1*p.2 ∈ atomBand A ∧ (c.1 = true ∨ endKey p.1 ≤ p.2.minFac), w p.1 p.2 := by
      refine sum_bij (fun z _ => (shortPart z,longPart z)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro z hz
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hz,mem_image_of_mem _ hz⟩,
          passes_screen hk ha hz⟩
      · intro z hz u hu he
        exact (canonical z hz).symm.trans ((congrArg (fun p : ℕ × ℕ => ofAtom K (p.1*p.2)) he).trans
          (canonical u hu))
      · rintro ⟨x,y⟩ h
        obtain ⟨hxy,hm,hf⟩ := mem_filter.mp h
        obtain ⟨hx,hy⟩ := mem_product.mp hxy
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
        obtain ⟨v,hv,he⟩ := join_parts hk ha hz hu hm hf
        exact ⟨v,hv,he⟩
    _ = _ := by rw [sum_filter,sum_product_right]

#print axioms endKey_le
#print axioms slice_rect

end Goldbach19.PrimeCut
