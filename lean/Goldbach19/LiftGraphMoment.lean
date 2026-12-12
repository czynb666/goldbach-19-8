import Mathlib

/-! # Weighted four-record count in a retained table

The two Cauchy inequalities use observations and then (label, cell) pairs.
The first diagonal excludes a repeated label at one observation. The second
is charged to the sum of squared cell-label multiplicities, not to a maximum.
-/

namespace Goldbach19.LiftGraph

open Finset
open scoped Classical

variable {α β γ : Type*}

/-- Multiplicity of label `s` in cell `y` after both deletions. -/
noncomputable def momentTag (X : Finset α) (ok : α → β → Prop) (cell : α → β → γ)
    (y : γ) (s : β) : ℝ :=
  ∑ i ∈ X, if ok i s ∧ cell i s = y then (1 : ℝ) else 0

/-- Ordered lift labels, a third label, and the two observations. The two
conjuncts are the vertex test and the additional common-label test. -/
noncomputable def momentWeight (X : Finset α) (A : Finset β) (ok : α → β → Prop)
    (cell : α → β → γ) (n : γ → ℝ) : ℝ :=
  ∑ st ∈ A ×ˢ A, ∑ p ∈ A, ∑ x ∈ X ×ˢ X,
    if (st.1 ≠ st.2 ∧ ok x.1 st.1 ∧ ok x.2 st.2 ∧ cell x.1 st.1 = cell x.2 st.2) ∧
        p ≠ st.1 ∧ p ≠ st.2 ∧ ok x.1 p ∧ ok x.2 p then
      n (cell x.1 p) * n (cell x.2 p) else 0

private theorem split_square (A : Finset β) (f : β → ℝ) :
    (∑ s ∈ A, f s) ^ 2 =
      (∑ s ∈ A, ∑ t ∈ A, if s ≠ t then f s * f t else 0) + ∑ s ∈ A, f s ^ 2 := by
  rw [pow_two, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  have hd : (∑ t ∈ A, if s = t then f s * f t else 0) = f s ^ 2 := by
    rw [sum_ite_eq_of_mem _ _ _ hs, pow_two]
  rw [← hd, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : s = t <;> simp [h]

private noncomputable def wt (ok : α → β → Prop) (cell : α → β → γ) (n : γ → ℝ)
    (i : α) (s : β) : ℝ :=
  if ok i s then n (cell i s) else 0

private noncomputable def arm (ok : α → β → Prop) (cell : α → β → γ) (n : γ → ℝ)
    (p : β) (y : γ) (s : β) (i : α) : ℝ :=
  if p ≠ s then (if ok i s ∧ cell i s = y then (1 : ℝ) else 0) * wt ok cell n i p else 0

private noncomputable def part (X : Finset α) (ok : α → β → Prop) (cell : α → β → γ)
    (n : γ → ℝ) (p : β) (y : γ) (s : β) : ℝ :=
  ∑ i ∈ X, arm ok cell n p y s i

private noncomputable def linkSum (X : Finset α) (A : Finset β) (ok : α → β → Prop)
    (cell : α → β → γ) (n : γ → ℝ) (p : β) (y : γ) : ℝ :=
  ∑ s ∈ A, part X ok cell n p y s

variable {X : Finset α} {A : Finset β} {Y : Finset γ}
  {ok : α → β → Prop} {cell : α → β → γ} {n : γ → ℝ} {N S R V : ℝ}

private theorem pull_cell (n : γ → ℝ) {i : α} {s : β} (hc : ok i s → cell i s ∈ Y) :
    (∑ y ∈ Y, n y * (if ok i s ∧ cell i s = y then (1 : ℝ) else 0)) =
      wt ok cell n i s := by
  by_cases ho : ok i s
  · rw [sum_eq_single_of_mem (cell i s) (hc ho)]
    · simp [wt, ho]
    · intro y _ hy
      simp [Ne.symm hy]
  · simp [wt, ho]

private theorem total_mass (hc : ∀ i ∈ X, ∀ s ∈ A, ok i s → cell i s ∈ Y)
    (hn : ∀ y ∈ Y, n y = ∑ s ∈ A, momentTag X ok cell y s) :
    (∑ i ∈ X, ∑ s ∈ A, wt ok cell n i s) = ∑ y ∈ Y, n y ^ 2 := by
  calc
    _ = ∑ i ∈ X, ∑ s ∈ A, ∑ y ∈ Y,
        n y * (if ok i s ∧ cell i s = y then (1 : ℝ) else 0) :=
      sum_congr rfl fun i hi => sum_congr rfl fun s hs => (pull_cell n (hc i hi s hs)).symm
    _ = ∑ y ∈ Y, ∑ i ∈ X, ∑ s ∈ A,
        n y * (if ok i s ∧ cell i s = y then (1 : ℝ) else 0) := sum_comm_cycle
    _ = ∑ y ∈ Y, n y * ∑ s ∈ A, momentTag X ok cell y s := by
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]
      simp only [momentTag, mul_sum]
    _ = _ := sum_congr rfl fun y hy => by rw [← hn y hy, pow_two]

/-- The weighted sum of `L` is the off-diagonal part of the sum of `D_i²`. -/
private theorem link_mass (n : γ → ℝ) (hc : ∀ i ∈ X, ∀ s ∈ A, ok i s → cell i s ∈ Y) :
    (∑ p ∈ A, ∑ y ∈ Y, n y * linkSum X A ok cell n p y) =
      ∑ i ∈ X, ∑ p ∈ A, ∑ s ∈ A, if p ≠ s then wt ok cell n i p * wt ok cell n i s else 0 := by
  calc
    _ = ∑ p ∈ A, ∑ s ∈ A, ∑ i ∈ X, ∑ y ∈ Y, n y * arm ok cell n p y s i := by
      refine sum_congr rfl fun p _ => ?_
      simp only [linkSum, part, mul_sum]
      symm
      exact sum_comm_cycle
    _ = ∑ i ∈ X, ∑ p ∈ A, ∑ s ∈ A, ∑ y ∈ Y, n y * arm ok cell n p y s i := sum_comm_cycle
    _ = _ := by
      refine sum_congr rfl fun i hi => sum_congr rfl fun p _ => sum_congr rfl fun s hs => ?_
      by_cases h : p ≠ s
      · simp only [arm, if_pos h, ← mul_assoc, ← sum_mul]
        rw [pull_cell n (hc i hi s hs), mul_comm]
      · simp [arm, h]

private theorem first_cs (hc : ∀ i ∈ X, ∀ s ∈ A, ok i s → cell i s ∈ Y)
    (hn : ∀ y ∈ Y, n y = ∑ s ∈ A, momentTag X ok cell y s)
    (hw : ∀ i ∈ X, ∀ s ∈ A, 0 ≤ wt ok cell n i s ∧ wt ok cell n i s ≤ R)
    (hV : (∑ y ∈ Y, n y ^ 2) = V) (hX : (X.card : ℝ) ≤ N) :
    V ^ 2 ≤ N * ((∑ p ∈ A, ∑ y ∈ Y, n y * linkSum X A ok cell n p y) + R * V) := by
  have hm := (total_mass hc hn).trans hV
  have hd : (∑ i ∈ X, ∑ s ∈ A, wt ok cell n i s ^ 2) ≤ R * V := by
    rw [← hm, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum]
    refine sum_le_sum fun s hs => ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hw i hi s hs).2 (hw i hi s hs).1
  calc
    _ ≤ (X.card : ℝ) * ∑ i ∈ X, (∑ s ∈ A, wt ok cell n i s) ^ 2 := by
      simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hm] using
        sum_mul_sq_le_sq_mul_sq X (fun _ => (1 : ℝ)) (fun i => ∑ s ∈ A, wt ok cell n i s)
    _ ≤ N * ∑ i ∈ X, (∑ s ∈ A, wt ok cell n i s) ^ 2 :=
      mul_le_mul_of_nonneg_right hX (sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ ((Nat.cast_nonneg _).trans hX)
      rw [link_mass n hc]
      simp only [split_square A, sum_add_distrib]
      exact add_le_add le_rfl hd

private theorem arm_eq (ok : α → β → Prop) (cell : α → β → γ) (n : γ → ℝ)
    (p : β) (y : γ) (s : β) (i : α) :
    arm ok cell n p y s i =
      if p ≠ s ∧ ok i s ∧ ok i p ∧ cell i s = y then n (cell i p) else 0 := by
  by_cases h : p ≠ s
  · by_cases hi : ok i p
    · simp [arm, wt, h, hi, ite_mul]
    · simp [arm, wt, h, hi]
  · simp [arm, h]

private theorem arm_product (n : γ → ℝ) (p t : β) (k : α) {i : α} {s : β}
    (hst : s ≠ t) (hc : ok i s → cell i s ∈ Y) :
    (∑ y ∈ Y, arm ok cell n p y s i * arm ok cell n p y t k) =
      if (s ≠ t ∧ ok i s ∧ ok k t ∧ cell i s = cell k t) ∧ p ≠ s ∧ p ≠ t ∧ ok i p ∧ ok k p then
        n (cell i p) * n (cell k p) else 0 := by
  by_cases h : (s ≠ t ∧ ok i s ∧ ok k t ∧ cell i s = cell k t) ∧ p ≠ s ∧ p ≠ t ∧ ok i p ∧ ok k p
  · rw [if_pos h]
    obtain ⟨⟨_, hi, hk, he⟩, hs, ht, hu, hv⟩ := h
    rw [sum_eq_single_of_mem (cell i s) (hc hi)]
    · simp [arm_eq, hi, hk, he, hs, ht, hu, hv]
    · intro y _ hy
      simp [arm_eq, Ne.symm hy]
  · rw [if_neg h]
    refine sum_eq_zero fun y _ => ?_
    by_cases ha : p ≠ s ∧ ok i s ∧ ok i p ∧ cell i s = y
    · have hb : ¬ (p ≠ t ∧ ok k t ∧ ok k p ∧ cell k t = y) := by
        intro hb
        exact h ⟨⟨hst, ha.2.1, hb.2.1, ha.2.2.2.trans hb.2.2.2.symm⟩,
          ha.1, hb.1, ha.2.2.1, hb.2.2.1⟩
      simp only [arm_eq, if_neg hb, mul_zero]
    · simp only [arm_eq, if_neg ha, zero_mul]

private theorem off_diagonal (n : γ → ℝ) (hc : ∀ i ∈ X, ∀ s ∈ A, ok i s → cell i s ∈ Y) :
    (∑ p ∈ A, ∑ y ∈ Y, ∑ s ∈ A, ∑ t ∈ A,
      if s ≠ t then part X ok cell n p y s * part X ok cell n p y t else 0) =
      momentWeight X A ok cell n := by
  unfold momentWeight
  rw [sum_comm (s := A ×ˢ A) (t := A)]
  simp only [sum_product]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_comm_cycle (s := A) (t := A) (u := Y)]
  refine sum_congr rfl fun s hs => sum_congr rfl fun t _ => ?_
  by_cases h : s = t
  · subst t
    simp
  · have hst : s ≠ t := h
    simp only [if_pos hst, part, sum_mul_sum]
    rw [← sum_comm_cycle (s := X) (t := X) (u := Y)]
    exact sum_congr rfl fun i hi => sum_congr rfl fun k _ => arm_product n p t k hst (hc i hi s hs)

private theorem part_sq (hw : ∀ i ∈ X, ∀ s ∈ A, 0 ≤ wt ok cell n i s ∧ wt ok cell n i s ≤ R)
    (hr : 0 ≤ R) {p : β} (hp : p ∈ A) (y : γ) (s : β) :
    part X ok cell n p y s ^ 2 ≤ R ^ 2 * momentTag X ok cell y s ^ 2 := by
  have h (i : α) (hi : i ∈ X) : 0 ≤ arm ok cell n p y s i ∧
      arm ok cell n p y s i ≤ R * (if ok i s ∧ cell i s = y then (1 : ℝ) else 0) := by
    by_cases q : ok i s ∧ cell i s = y
    · by_cases he : p ≠ s
      · simpa only [arm, if_pos q, if_pos he, one_mul, mul_one] using hw i hi p hp
      · simpa only [arm, if_neg he, if_pos q, mul_one] using And.intro (le_refl (0 : ℝ)) hr
    · simpa only [arm, if_neg q, zero_mul, ite_self, mul_zero] using
        And.intro (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
  have hl : 0 ≤ part X ok cell n p y s := by
    unfold part
    exact sum_nonneg fun i hi => (h i hi).1
  have hu : part X ok cell n p y s ≤ R * momentTag X ok cell y s := by
    rw [part, momentTag, mul_sum]
    exact sum_le_sum fun i hi => (h i hi).2
  rw [← mul_pow]
  exact pow_le_pow_left₀ hl hu 2

private theorem same_label (Y : Finset γ)
    (hw : ∀ i ∈ X, ∀ s ∈ A, 0 ≤ wt ok cell n i s ∧ wt ok cell n i s ≤ R)
    (hr : 0 ≤ R) (hA : (A.card : ℝ) ≤ S) :
    (∑ p ∈ A, ∑ y ∈ Y, ∑ s ∈ A, part X ok cell n p y s ^ 2) ≤
      S * (R ^ 2 * ∑ y ∈ Y, ∑ s ∈ A, momentTag X ok cell y s ^ 2) := by
  calc
    _ ≤ ∑ _p ∈ A, ∑ y ∈ Y, ∑ s ∈ A, R ^ 2 * momentTag X ok cell y s ^ 2 :=
      sum_le_sum fun _ hp => sum_le_sum fun y _ => sum_le_sum fun s _ => part_sq hw hr hp y s
    _ = (A.card : ℝ) * (R ^ 2 * ∑ y ∈ Y, ∑ s ∈ A, momentTag X ok cell y s ^ 2) := by
      rw [sum_const, nsmul_eq_mul]
      simp only [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right hA (mul_nonneg (sq_nonneg _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))

private theorem second_cs (hc : ∀ i ∈ X, ∀ s ∈ A, ok i s → cell i s ∈ Y)
    (hw : ∀ i ∈ X, ∀ s ∈ A, 0 ≤ wt ok cell n i s ∧ wt ok cell n i s ≤ R)
    (hr : 0 ≤ R) (hV : (∑ y ∈ Y, n y ^ 2) = V) (hv : 0 < V) (hA : (A.card : ℝ) ≤ S) :
    (∑ p ∈ A, ∑ y ∈ Y, n y * linkSum X A ok cell n p y) ^ 2 ≤ S * V *
      (momentWeight X A ok cell n + S * (R ^ 2 * ∑ y ∈ Y, ∑ s ∈ A, momentTag X ok cell y s ^ 2)) := by
  calc
    _ ≤ (∑ _p ∈ A, ∑ y ∈ Y, n y ^ 2) * ∑ p ∈ A, ∑ y ∈ Y, linkSum X A ok cell n p y ^ 2 := by
      simpa only [sum_product] using sum_mul_sq_le_sq_mul_sq (A ×ˢ Y)
        (fun z => n z.2) (fun z => linkSum X A ok cell n z.1 z.2)
    _ ≤ _ := by
      refine mul_le_mul ?_ ?_ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg ((Nat.cast_nonneg _).trans hA) hv.le)
      · rw [sum_const, nsmul_eq_mul, hV]
        exact mul_le_mul_of_nonneg_right hA hv.le
      · simp only [linkSum, split_square A, sum_add_distrib]
        rw [off_diagonal n hc]
        exact add_le_add le_rfl (same_label Y hw hr hA)

private theorem moment_numeric {T M E : ℝ} (hN : 0 < N) (hS : 0 < S) (hv : 0 < V)
    (hr : 0 ≤ R) (hR : R ≤ 128 * S) (he : 0 ≤ E) (hE : E ≤ 2 ^ 10 * S * N)
    (hcut : 2 * R * N ≤ V) (hbig : 2 ^ 27 * S ^ 5 * N ^ 3 ≤ V ^ 3)
    (h₁ : V ^ 2 ≤ N * (T + R * V)) (h₂ : T ^ 2 ≤ S * V * (M + S * (R ^ 2 * E))) :
    V ^ 3 / (8 * N ^ 2 * S) ≤ M := by
  have ht : V ^ 2 ≤ 2 * N * T := by
    linarith only [h₁, mul_le_mul_of_nonneg_right hcut hv.le]
  have hm : V ^ 3 ≤ 4 * N ^ 2 * S * (M + S * (R ^ 2 * E)) := by
    apply le_of_mul_le_mul_right _ hv
    linarith only [pow_le_pow_left₀ (sq_nonneg V) ht 2,
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg (2 * N))]
  have hd : S * (R ^ 2 * E) ≤ S * ((128 * S) ^ 2 * (2 ^ 10 * S * N)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hr hR 2) hE he (sq_nonneg _)) hS.le
  have hb : 8 * N ^ 2 * S * (S * (R ^ 2 * E)) ≤ V ^ 3 := by
    apply le_trans _ hbig
    apply (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 8 * N ^ 2 * S)).trans_eq
    ring
  rw [div_le_iff₀ (by positivity)]
  linarith only [hm, hb]

/-- Lower bound for the full weighted sum with three pairwise distinct labels.
Only retained records have to land in `Y`. No two-label uniqueness is needed. -/
theorem moment_bound (X : Finset α) (A : Finset β) (Y : Finset γ)
    (ok : α → β → Prop) (cell : α → β → γ) (n : γ → ℝ)
    (hc : ∀ i ∈ X, ∀ s ∈ A, ok i s → cell i s ∈ Y)
    (hn : ∀ y ∈ Y, n y = ∑ s ∈ A, momentTag X ok cell y s)
    (hX : (X.card : ℝ) ≤ N) (hA : (A.card : ℝ) ≤ S) (hN : 0 < N) (hS : 0 < S)
    (hV : (∑ y ∈ Y, n y ^ 2) = V) (hv : 0 < V)
    (hcap : ∀ y ∈ Y, n y ≤ R) (hr : 0 ≤ R) (hR : R ≤ 128 * S)
    (hE : (∑ y ∈ Y, ∑ s ∈ A, momentTag X ok cell y s ^ 2) ≤ 2 ^ 10 * S * N)
    (hcut : 2 * R * N ≤ V) (hbig : 2 ^ 27 * S ^ 5 * N ^ 3 ≤ V ^ 3) :
    V ^ 3 / (8 * N ^ 2 * S) ≤ momentWeight X A ok cell n := by
  have hw : ∀ i ∈ X, ∀ s ∈ A, 0 ≤ wt ok cell n i s ∧ wt ok cell n i s ≤ R := by
    intro i hi s hs
    unfold wt
    by_cases ho : ok i s
    · rw [if_pos ho]
      have hy := hc i hi s hs ho
      refine ⟨?_, hcap _ hy⟩
      rw [hn _ hy]
      refine sum_nonneg fun t _ => ?_
      unfold momentTag
      refine sum_nonneg fun j _ => ?_
      split <;> norm_num
    · rw [if_neg ho]
      exact ⟨le_rfl, hr⟩
  exact moment_numeric hN hS hv hr hR
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hE hcut hbig
    (first_cs hc hn hw hV hX) (second_cs hc hw hr hV hv hA)

section Table

variable [DecidableEq β] [DecidableEq γ] {I : Finset (α × β)}

theorem momentTag_table (hI : I ⊆ X ×ˢ A) (g : α × β → γ) (y : γ) (s : β) :
    momentTag X (fun i t => (i, t) ∈ I) (fun i t => g (i, t)) y s =
      ((I.filter fun w => g w = y ∧ w.2 = s).card : ℝ) := by
  have hsum : momentTag X (fun i t => (i, t) ∈ I) (fun i t => g (i, t)) y s =
      ∑ _i ∈ X.filter (fun i => (i, s) ∈ I ∧ g (i, s) = y), (1 : ℝ) := by
    unfold momentTag
    rw [sum_filter] <;> exact sum_congr rfl fun _ _ => by split_ifs <;> rfl
  rw [hsum, sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
  refine card_bij (fun i _ => (i, s)) ?_ ?_ ?_
  · intro i hi
    obtain ⟨_, hm, hy⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hm, hy, rfl⟩
  · intro i _ k _ he
    exact congrArg Prod.fst he
  · rintro ⟨i, t⟩ ht
    obtain ⟨hm, hy, he⟩ := mem_filter.mp ht
    change t = s at he
    subst t
    exact ⟨i, mem_filter.mpr ⟨(mem_product.mp (hI hm)).1, hm, hy⟩, rfl⟩

/-- The two successive filters are the vertex and common-label filters. -/
theorem momentWeight_table [DecidableEq α] (X : Finset α) (A : Finset β)
    (I : Finset (α × β)) (g : α × β → γ) (n : γ → ℝ) :
    momentWeight X A (fun i s => (i, s) ∈ I) (fun i s => g (i, s)) n =
      ∑ st ∈ A ×ˢ A, ∑ p ∈ A, ∑ x ∈ ((X ×ˢ X).filter (fun x =>
        st.1 ≠ st.2 ∧ (x.1, st.1) ∈ I ∧ (x.2, st.2) ∈ I ∧ g (x.1, st.1) = g (x.2, st.2))).filter
        (fun x => p ≠ st.1 ∧ p ≠ st.2 ∧ (x.1, p) ∈ I ∧ (x.2, p) ∈ I),
          n (g (x.1, p)) * n (g (x.2, p)) := by
  unfold momentWeight
  refine sum_congr rfl fun st _ => sum_congr rfl fun p _ => ?_
  rw [filter_filter, sum_filter] <;> exact sum_congr rfl fun _ _ => by split_ifs <;> rfl

/-- Version with the counts of a subtable of `X ×ˢ A` as inputs. -/
theorem table_moment (X : Finset α) (A : Finset β) (Y : Finset γ) (I : Finset (α × β))
    (g : α × β → γ) (n : γ → ℝ) (hI : I ⊆ X ×ˢ A) (hc : ∀ w ∈ I, g w ∈ Y)
    (hn : ∀ y ∈ Y, n y = ((I.filter fun w => g w = y).card : ℝ))
    (hX : (X.card : ℝ) ≤ N) (hA : (A.card : ℝ) ≤ S) (hN : 0 < N) (hS : 0 < S)
    (hV : (∑ y ∈ Y, n y ^ 2) = V) (hv : 0 < V)
    (hcap : ∀ y ∈ Y, n y ≤ R) (hr : 0 ≤ R) (hR : R ≤ 128 * S)
    (hE : (∑ y ∈ Y, ∑ s ∈ A, ((I.filter fun w => g w = y ∧ w.2 = s).card : ℝ) ^ 2) ≤
      2 ^ 10 * S * N)
    (hcut : 2 * R * N ≤ V) (hbig : 2 ^ 27 * S ^ 5 * N ^ 3 ≤ V ^ 3) :
    V ^ 3 / (8 * N ^ 2 * S) ≤
      momentWeight X A (fun i s => (i, s) ∈ I) (fun i s => g (i, s)) n := by
  refine moment_bound X A Y (fun i s => (i, s) ∈ I) (fun i s => g (i, s)) n
    (fun i _ s _ h => hc (i, s) h) ?_ hX hA hN hS hV hv hcap hr hR ?_ hcut hbig
  · intro y hy
    have hm : ∀ w ∈ I.filter (fun w => g w = y), w.2 ∈ A :=
      fun _ hw => (mem_product.mp (hI (mem_filter.mp hw).1)).2
    rw [hn y hy, card_eq_sum_card_fiberwise (f := Prod.snd) (t := A) hm, Nat.cast_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [momentTag_table hI g y s, filter_filter]
  · apply le_trans _ hE
    refine sum_le_sum fun y _ => sum_le_sum fun s _ => ?_
    rw [momentTag_table hI g y s]

end Table

#print axioms moment_bound
#print axioms table_moment
#print axioms momentWeight_table

end Goldbach19.LiftGraph
