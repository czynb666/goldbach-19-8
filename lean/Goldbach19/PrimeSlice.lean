import Goldbach19.PrimeClasses
import Goldbach19.DyadicBoxes

/-! # Selecting a dyadic piece after splitting one atom

The coefficients may already include sums over all remaining factors and
all observations. The selection is made after taking this entire sum. -/

namespace Goldbach19.PrimeCut

open Finset Boxes

abbrev Tag := ℕ × ℕ × ℕ

def original (z : Tag) := z.1*z.2.1*z.2.2

def shortPart (z : Tag) := if z.2.2 = 1 then z.2.1 else z.1*z.2.1

def longPart (z : Tag) := if z.2.2 = 1 then z.1 else z.2.2

def sliceKey (z : Tag) : Bool × ℕ := (decide (z.2.2 = 1), Nat.log 2 (shortPart z))

theorem recover (z : Tag) : shortPart z * longPart z = original z := by
  unfold shortPart longPart original
  split
  next h => rw [h,mul_one,mul_comm]
  · rfl

noncomputable def ofAtom (K m : ℕ) : Tag :=
  if h : 1 < K ∧ K^2 < m then (exists_unique_class h.1 h.2).exists.choose
  else (1,1,1)

variable {K m Y : ℕ} {U : Finset ℕ}

theorem ofAtom_spec (hk : 1 < K) (hm : K^2 < m) :
    Stop K m (ofAtom K m).1 (ofAtom K m).2.1 (ofAtom K m).2.2 := by
  apply (stop_iff_classes hk hm _).mpr
  rw [ofAtom,dite_eq_left (And.intro hk hm)]
  exact (exists_unique_class hk hm).exists.choose_spec

theorem original_ofAtom (hk : 1 < K) (hm : K^2 < m) : original (ofAtom K m) = m :=
  (ofAtom_spec hk hm).1

noncomputable def records (K : ℕ) (U : Finset ℕ) : Finset Tag := U.image (ofAtom K)

theorem mem_records (hk : 1 < K) (hu : ∀ m ∈ U, K^2 < m) (z : Tag) :
    z ∈ records K U ↔ original z ∈ U ∧ Stop K (original z) z.1 z.2.1 z.2.2 := by
  constructor
  · intro h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    rw [original_ofAtom hk (hu _ hm)]
    exact ⟨hm,ofAtom_spec hk (hu _ hm)⟩
  · rintro ⟨hm,hs⟩
    have h := hu _ hm
    exact mem_image.mpr ⟨_,hm,(exists_unique_class hk h).unique
      ((stop_iff_classes hk h _).mp (ofAtom_spec hk h)) ((stop_iff_classes hk h _).mp hs)⟩

theorem short_range {z : Tag} (hk : 1 < K) (hm : K^2 < m)
    (h : Stop K m z.1 z.2.1 z.2.2) :
    K ≤ shortPart z ∧ shortPart z ≤ m := by
  have hprod : shortPart z * longPart z = m := (recover z).trans h.1
  have hl : 0 < longPart z := by
    unfold longPart
    split
    · exact h.2.1
    · exact h.2.2.2.1
  refine ⟨?_,(Nat.le_mul_of_pos_right _ hl).trans_eq hprod⟩
  unfold shortPart
  split
  next he =>
    rw [he] at h
    exact (stop_last_large hk hm h).le
  · exact_mod_cast h.2.2.2.2.2.1

theorem record_sum (hk : 1 < K) (hu : ∀ m ∈ U, K^2 < m) (w : ℕ → ℂ) :
    (∑ m ∈ U, w m) = ∑ z ∈ records K U, w (original z) := by
  have hinj : Set.InjOn (ofAtom K) (U : Set ℕ) := by
    intro a ha b hb he
    exact (original_ofAtom hk (hu a ha)).symm.trans
      ((congrArg original he).trans (original_ofAtom hk (hu b hb)))
  rw [records,sum_image hinj]
  exact sum_congr rfl fun m hm => congrArg w (original_ofAtom hk (hu _ hm)).symm

noncomputable def slice (K : ℕ) (U : Finset ℕ) (c : Bool × ℕ) : Finset Tag :=
  (records K U).filter fun z => sliceKey z = c

theorem slice_sum (hk : 1 < K) (hu : ∀ m ∈ U, K^2 < m ∧ m ≤ Y) (w : ℕ → ℂ) :
    (∑ m ∈ U, w m) =
      ∑ c ∈ (univ : Finset Bool) ×ˢ range (depth Y), ∑ z ∈ slice K U c, w (original z) := by
  have h := fun m hm => (hu m hm).1
  unfold slice
  rw [record_sum hk h, sum_fiberwise_eq_sum_filter]
  have hkey (z : Tag) (hz : z ∈ records K U) :
      sliceKey z ∈ (univ : Finset Bool) ×ˢ range (depth Y) := by
    obtain ⟨hu',hs⟩ := (mem_records hk h z).mp hz
    have ht := (short_range (z:=z) hk (h _ hu') hs).2.trans (hu _ hu').2
    exact mem_product.mpr ⟨mem_univ _, mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) ht))⟩
  rw [filter_eq_self.mpr hkey]


/-- At most twice the dyadic depth is lost. The observation phases and any
outer factor weights are absorbed in `w` before selecting a piece. -/
theorem select_slice (hk : 1 < K) (hu : ∀ m ∈ U, K^2 < m ∧ m ≤ Y)
    (w : ℕ → ℂ) (hn : 0 < ‖∑ m ∈ U, w m‖) :
    ∃ c : Bool × ℕ, c.2 < depth Y ∧ (slice K U c).Nonempty ∧
      ‖∑ m ∈ U, w m‖ ≤ 2*(depth Y:ℝ)*‖∑ z ∈ slice K U c, w (original z)‖ := by
  let C := (univ : Finset Bool) ×ˢ range (depth Y)
  let a (c : Bool × ℕ) := ∑ z ∈ slice K U c, w (original z)
  have h0 : C.Nonempty :=
    ⟨(false,0),mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.succ_pos _)⟩⟩
  obtain ⟨c,hc,hm⟩ := exists_max_image C (fun t => ‖a t‖) h0
  have hle : ‖∑ m ∈ U, w m‖ ≤ 2*(depth Y:ℝ)*‖a c‖ := by
    rw [slice_sum hk hu w]
    apply (norm_sum_le C a).trans
    apply (sum_le_sum hm).trans
    simp only [sum_const,nsmul_eq_mul,C,card_product,card_univ,Fintype.card_bool,card_range,
      Nat.cast_mul,Nat.cast_ofNat,le_refl]
  refine ⟨c,mem_range.mp (mem_product.mp hc).2,?_,hle⟩
  by_contra h
  have he := not_nonempty_iff_eq_empty.mp h
  have hh := hn.trans_le hle
  simp [a,he] at hh

end Goldbach19.PrimeCut
