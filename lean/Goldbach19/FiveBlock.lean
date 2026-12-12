import Goldbach19.WidthGap
import Goldbach19.FiveAtoms

/-! # Exactly five large zeta or logarithm factors

We keep individual atoms. All remaining factors, including all restricted
Möbius factors, enter the residual product. The same large signed pairing
and all folded bounds are retained. -/

namespace Goldbach19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j}

noncomputable def bigAtoms (s : Shape (4*X) j) : Finset (Part j) :=
  univ.filter fun i => threshold X < (width s i:ℝ)

noncomputable def residueMass (s : Shape (4*X) j) : ℕ := mass s (bigAtoms s)ᶜ

structure FiveBlock (ψ : ℝ → ℝ) (X : ℕ) (δ : ℝ) (t : AddCircle (1:ℝ))
    (J : Finset ℕ) (V P : ℝ) (j : ℕ) (s : Shape (4*X) j) : Prop where
  narrow : NarrowBlock ψ X δ t J V P j s
  gap : WidthGap s
  order : 5 ≤ j
  number : (bigAtoms s).card = 5
  flat : ∀ i ∈ bigAtoms s, ∃ a : FlatIndex j, i = .inr a
  small : ∀ i ∈ bigAtoms s, ((width s i:ℝ) * residueMass s)^4 < (length s:ℝ)
  pair : ∀ i ∈ bigAtoms s, ∀ k ∈ bigAtoms s, i ≠ k →
    (threshold X)^3 < (width s i:ℝ) * width s k

theorem length_gt_one (hx : 0 < X) (hd : 0 < δ) (hb : ProductBlock ψ X δ t J V P j s) :
    1 < (length s:ℝ) :=
  lt_of_le_of_lt (Real.one_le_rpow (by exact_mod_cast hx) (by positivity)) hb.long

set_option maxRecDepth 4096 in
theorem five_of_gap (hx : 0 < X) (hd : 0 < δ) (hb : NarrowBlock ψ X δ t J V P j s)
    (hg : WidthGap s) : FiveBlock ψ X δ t J V P j s := by
  let w (i : Part j) := (width s i:ℝ)
  obtain ⟨hT,hpow,_,_⟩ := threshold_bounds hx
  obtain ⟨ha,hs⟩ := atom_widths hx hb
  have he : ∏ i, w i = (length s:ℝ) := real_mass s univ
  have hw (i) : 1 ≤ w i := by unfold w; exact_mod_cast width_pos s i
  have hu : (length s:ℝ) ≤ (threshold X)^8 := by
    rw [hpow]
    exact_mod_cast hb.flat.product.upper.le
  have hgap (A : Finset (Part j)) : (∏ i ∈ A, w i) ≤ (threshold X)^3 →
      (∏ i ∈ A, w i)^4 < (length s:ℝ) := by
    unfold w
    rw [real_mass]
    exact hg A
  obtain ⟨h5,hsmall,hpair⟩ := five_atoms w hw (length_gt_one hx hd hb.flat.product)
    hT he hu ha hgap
  have hflat (i) (hi : i ∈ bigAtoms s) : ∃ a : FlatIndex j, i = .inr a := by
    rcases i with i|i
    · exact False.elim ((hs i).not_gt (mem_filter.mp hi).2)
    exact ⟨i,rfl⟩
  have hN : (bigAtoms s).card = 5 := h5
  have hj : 5 ≤ j := by
    have hsub : bigAtoms s ⊆ (univ : Finset (FlatIndex j)).image (Sum.inr : FlatIndex j → Part j) := by
      intro i hi
      obtain ⟨a,rfl⟩ := hflat i hi
      exact mem_image.mpr ⟨a,mem_univ _,rfl⟩
    have h := (card_le_card hsub).trans card_image_le
    rw [hN,card_univ] at h
    simp only [FlatIndex,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] at h
    omega
  refine ⟨hb,hg,hj,hN,hflat,?_,hpair⟩
  intro i hi
  unfold residueMass
  rw [← real_mass]
  exact hsmall i hi

end Goldbach19.Boxes
