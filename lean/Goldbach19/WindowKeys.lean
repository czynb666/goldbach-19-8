import Goldbach19.LabelPrefix

/-! # Screening a product window by two complementary comparisons -/

namespace Goldbach19.Collision

variable {α β : Type}

def windowKeys (Y A : ℕ) (x : α → ℕ) (y : β → ℕ) : List ((α → ℕ) × (β → ℕ)) :=
  [(x, fun m => (2*A-1)/y m + 1), (fun s => Y - x s, fun m => Y - (A-1)/y m)]

variable {Y A : ℕ} {x : α → ℕ} {y : β → ℕ} {s : α} {m : β}

private theorem windowKeys_iff (hA : 0 < A) (hx : x s ≤ Y) (hy : 0 < y m) :
    (windowKeys Y A x y).all (fun c => decide (c.1 s < c.2 m)) = true ↔
      x s * y m ∈ Finset.Ico A (2*A) := by
  have hflip : Y - x s < Y - (A-1)/y m ↔ (A-1)/y m < x s := by omega
  simp only [windowKeys, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq]
  rw [Nat.lt_add_one_iff, Nat.le_div_iff_mul_le hy, hflip, Nat.div_lt_iff_lt_mul hy,
    Finset.mem_Ico]
  omega

theorem screened_window {f : β → α → ℂ} (hA : 0 < A) (hx : x s ≤ Y) (hy : 0 < y m) :
    screened f (windowKeys Y A x y) m s =
      if x s * y m ∈ Finset.Ico A (2*A) then f m s else 0 := by
  simp only [screened, windowKeys_iff hA hx hy, mul_ite, mul_one, mul_zero]

theorem screened_window_head {f : β → α → ℂ} {p : α → ℕ}
    (hA : 0 < A) (hx : x s ≤ Y) (hy : 0 < y m) :
    screened f ((p, fun m => (y m).minFac + 1) :: windowKeys Y A x y) m s =
      if x s * y m ∈ Finset.Ico A (2*A) ∧ p s ≤ (y m).minFac then f m s else 0 := by
  simp only [screened, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, Nat.lt_add_one_iff,
    windowKeys_iff hA hx hy, and_comm, mul_ite, mul_one, mul_zero]

theorem windowKeys_le {c : (α → ℕ) × (β → ℕ)} (hx : x s ≤ Y) (hc : c ∈ windowKeys Y A x y) :
    c.1 s ≤ Y := by
  rw [windowKeys, List.mem_cons, List.mem_singleton] at hc
  rcases hc with rfl | rfl
  · exact hx
  · exact Nat.sub_le _ _

end Goldbach19.Collision
