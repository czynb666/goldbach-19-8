import Mathlib

/-! # Fixed-label graphs from a retained table

Observations and prime labels are kept as separate natural numbers. Vertices are
ordered observation pairs, not pairs of cells. In particular the label of a
retained record is never recovered from the cell number alone.
-/

namespace Goldbach19.LiftGraph

open Finset

variable (X : Finset ℕ) (I : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ)

def vertices (st : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (X ×ˢ X).filter fun x => st.1 ≠ st.2 ∧ (x.1, st.1) ∈ I ∧ (x.2, st.2) ∈ I ∧
    g (x.1, st.1) = g (x.2, st.2)

def parked (st : ℕ × ℕ) (p : ℕ) : Finset (ℕ × ℕ) :=
  (vertices X I g st).filter fun x => p ≠ st.1 ∧ p ≠ st.2 ∧
    (x.1, p) ∈ I ∧ (x.2, p) ∈ I

def contact (p : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (g (x.1, p), g (x.2, p))

def entries (st b : ℕ × ℕ) (p : ℕ) : Finset (ℕ × ℕ) :=
  (parked X I g st p).filter fun x => contact g p x = b

noncomputable def occupancy (y : ℕ) : ℝ := ((I.filter fun w => g w = y).card : ℝ)

noncomputable def tagged (y p : ℕ) : ℝ :=
  ((I.filter fun w => g w = y ∧ w.2 = p).card : ℝ)

noncomputable def pairWeight (b : ℕ × ℕ) : ℝ := occupancy I g b.1 * occupancy I g b.2

noncomputable def loads (A : Finset ℕ) (st b : ℕ × ℕ) : ℝ :=
  ∑ p ∈ A, ((entries X I g st b p).card : ℝ)

/-- Exact two-label uniqueness is sufficient; no factor three is needed. -/
def TwoCells : Prop :=
  ∀ ⦃i j p q : ℕ⦄, p ≠ q → (i, p) ∈ I → (j, p) ∈ I → (i, q) ∈ I → (j, q) ∈ I →
    g (i, p) = g (j, p) → g (i, q) = g (j, q) → i = j

variable {X I g} {A Y : Finset ℕ} {st b b' x : ℕ × ℕ} {p : ℕ}

theorem mem_vertices : x ∈ vertices X I g st ↔
    (x.1 ∈ X ∧ x.2 ∈ X) ∧ st.1 ≠ st.2 ∧ (x.1, st.1) ∈ I ∧ (x.2, st.2) ∈ I ∧
    g (x.1, st.1) = g (x.2, st.2) := by
  rw [vertices, mem_filter, mem_product]

theorem mem_entries : x ∈ entries X I g st b p ↔
    x ∈ vertices X I g st ∧ p ≠ st.1 ∧ p ≠ st.2 ∧ (x.1, p) ∈ I ∧ (x.2, p) ∈ I ∧
    contact g p x = b := by
  simp only [entries, parked, mem_filter, and_assoc]

theorem entries_sub (st b : ℕ × ℕ) (p : ℕ) : entries X I g st b p ⊆ vertices X I g st :=
  fun _ hx => (mem_entries.mp hx).1

theorem entries_unique (hx : x ∈ entries X I g st b p) (hy : x ∈ entries X I g st b' p) :
    b = b' := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2

theorem entries_cap {μ : ℝ} (ht : TwoCells I g)
    (hb : tagged I g b.1 p ≤ μ) : ((entries X I g st b p).card : ℝ) ≤ μ := by
  apply le_trans _ hb
  unfold tagged
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun z : ℕ × ℕ => (z.1, p))
  · intro z hz
    obtain ⟨_, _, _, hz₁, _, he⟩ := mem_entries.mp hz
    exact mem_filter.mpr ⟨hz₁, congrArg Prod.fst he, rfl⟩
  · intro z hz w hw he
    obtain ⟨hz', _, hp, _, hz₂, hgz⟩ := mem_entries.mp hz
    obtain ⟨hw', _, _, _, hw₂, hgw⟩ := mem_entries.mp hw
    obtain ⟨_, _, _, hzt, ez⟩ := mem_vertices.mp hz'
    obtain ⟨_, _, _, hwt, ew⟩ := mem_vertices.mp hw'
    have hf := congrArg Prod.fst he
    change z.1 = w.1 at hf
    refine Prod.ext hf (ht hp hz₂ hw₂ hzt hwt (congrArg Prod.snd (hgz.trans hgw.symm)) ?_)
    rw [← ez, ← ew, hf]

/-- Count a vertex once in the full square of the cell in which it was formed. -/
theorem sum_vertices_le (X : Finset ℕ) (A : Finset ℕ) (hy : ∀ w ∈ I, g w ∈ Y) :
    (∑ st ∈ A ×ˢ A, ((vertices X I g st).card : ℝ)) ≤
      ∑ y ∈ Y, (occupancy I g y) ^ 2 := by
  let U := (A ×ˢ A).sigma (vertices X I g)
  let Z := fun y => I.filter fun w => g w = y
  let T := Y.sigma fun y => Z y ×ˢ Z y
  let enc : (Σ _ : ℕ × ℕ, ℕ × ℕ) → (Σ _ : ℕ, (ℕ × ℕ) × (ℕ × ℕ)) :=
    fun z => ⟨g (z.2.1, z.1.1), (z.2.1, z.1.1), (z.2.2, z.1.2)⟩
  let dec : (Σ _ : ℕ, (ℕ × ℕ) × (ℕ × ℕ)) → (Σ _ : ℕ × ℕ, ℕ × ℕ) :=
    fun z => ⟨(z.2.1.2, z.2.2.2), (z.2.1.1, z.2.2.1)⟩
  have hh : U.card ≤ T.card := by
    apply card_le_card_of_injOn enc
    · intro z hz
      obtain ⟨_, _, h₁, h₂, he⟩ := mem_vertices.mp (mem_sigma.mp hz).2
      exact mem_sigma.mpr ⟨hy _ h₁, mem_product.mpr
        ⟨mem_filter.mpr ⟨h₁, rfl⟩, mem_filter.mpr ⟨h₂, he.symm⟩⟩⟩
    · intro z _ w _ he
      exact congrArg dec he
  simp only [U, T, card_sigma, card_product] at hh
  simpa only [Z, occupancy, sq, Nat.cast_sum, Nat.cast_mul] using
    (Nat.cast_le (α := ℝ)).mpr hh

/-- Group the weighted contribution by the two contact cells. -/
theorem loads_sum (X A : Finset ℕ) (hy : ∀ w ∈ I, g w ∈ Y) (st : ℕ × ℕ) :
    (∑ b ∈ Y ×ˢ Y, pairWeight I g b * loads X I g A st b) =
      ∑ p ∈ A, ∑ x ∈ parked X I g st p, pairWeight I g (contact g p x) := by
  simp only [loads, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have hm : ∀ x ∈ parked X I g st p, contact g p x ∈ Y ×ˢ Y := by
    intro x hx
    obtain ⟨_, _, _, h₁, h₂⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨hy _ h₁, hy _ h₂⟩
  rw [← sum_fiberwise_of_maps_to' hm (pairWeight I g)]
  exact sum_congr rfl fun b _ => by rw [sum_const, nsmul_eq_mul, mul_comm]; rfl

/-- A support test bounded by a product `U_s U_t` gives both sums needed
in the weighted selection. The diagonal is allowed in the upper bounds. -/
theorem pair_costs {C : ℕ × ℕ → ℝ} {U : ℕ → ℝ} {S U₀ : ℝ}
    (hu : ∀ s ∈ A, 0 ≤ U s)
    (hpair : ∀ st ∈ A ×ˢ A, C st ^ 2 ≤ U st.1 * U st.2)
    (ha : (A.card : ℝ) ≤ S) (hs : ∑ s ∈ A, U s ≤ U₀) :
    (∑ st ∈ A ×ˢ A, C st) ≤ S * U₀ ∧ (∑ st ∈ A ×ˢ A, C st ^ 2) ≤ U₀ ^ 2 := by
  have h0 : 0 ≤ ∑ s ∈ A, U s := sum_nonneg hu
  have hs0 := h0.trans hs
  have hsq : (∑ st ∈ A ×ˢ A, C st ^ 2) ≤ U₀ ^ 2 := by
    refine (sum_le_sum hpair).trans ?_
    rw [sum_product]
    simp only [← mul_sum, ← sum_mul]
    rw [← sq]
    exact pow_le_pow_left₀ h0 hs 2
  refine ⟨?_, hsq⟩
  have hS := (Nat.cast_nonneg A.card).trans ha
  apply le_of_sq_le_sq _ (mul_nonneg hS hs0)
  have h := sum_mul_sq_le_sq_mul_sq (A ×ˢ A) (fun _ => (1 : ℝ)) C
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_product, Nat.cast_mul] at h
  rw [mul_pow]
  exact h.trans (mul_le_mul (by rw [sq]; exact mul_self_le_mul_self (by positivity) ha)
    hsq (sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _))

end Goldbach19.LiftGraph
