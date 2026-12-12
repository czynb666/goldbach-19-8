import Goldbach19.SingleAtom

/-! # Elimination of single atoms at and above the quarter power

The inequality concerns a whole high-sample block. It uses one atom in
one large signed product. Its truth does not require all of the individual
products to be large at every observation. -/

namespace Goldbach19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Collision Filter

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P C : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j}

private theorem combine {x N v e R F Z D T : ℝ} (hx : 0 < x) (hn : 0 < N)
    (he : N*v ≤ F*e) (hv : 0 < v)
    (hb : e^2 ≤ 1048576*Z*T^2*N*D^2*R)
    (hr : Z*D^2*R*v^2 ≤ 66816*x^(27/8+δ/2))
    (hp : 0 ≤ F*T) (hf : F*T*1048576 ≤ x^(δ/4)) :
    N*v^4 ≤ x*x^(19/8+δ) := by
  apply le_of_mul_le_mul_left _ hn
  have ha : (N*v)^2 ≤ F^2 * (1048576*Z*T^2*N*D^2*R) := (pow_le_pow_left₀ (mul_pos hn hv).le he 2).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  have hc := pow_le_pow_left₀ (by positivity : 0 ≤ F*T*1048576) hf 2
  calc
    _ = (N*v)^2 * v^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
    _ = 1048576 * (F*T)^2 * N * (Z*D^2*R*v^2) := by ring
    _ ≤ 1048576 * (F*T)^2 * N * (66816*x^(27/8+δ/2)) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ ≤ (F*T*1048576)^2 * N * x^(27/8+δ/2) := by
      linarith only [show 0 ≤ (F*T)^2 * N * x^(27/8+δ/2) by positivity]
    _ ≤ (x^(δ/4))^2 * N * x^(27/8+δ/2) := by gcongr
    _ = _ := by
      rw [mul_comm _ N, mul_assoc, ← Real.rpow_mul_natCast hx.le,
        ← Real.rpow_add hx, mul_comm x,← Real.rpow_add_one hx.ne']
      congr 2
      push_cast
      ring

set_option maxRecDepth 4096 in
/-- The first frequency width for which the sparse argument pays the
entire required fourth-power bound. Equality is included. -/
theorem quarter_atom (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (hd : 0 < δ) (hg : 128 ≤ (X:ℝ)^(δ/2))
    (hb : FlatBlock ψ X δ t J V P j s) (i : FlatIndex j)
    (hc : 0 < C)
    (hcoef : ∀ m ≤ 4*X, |rest s (.inr i) m| ≤ C)
    (hbudget : loss (4*X) * (C * logCost (4*X) * (depth (4*X):ℝ)) * 1048576 ≤
      (X:ℝ)^(δ/4))
    (hw : (X:ℝ)^(1/4:ℝ) ≤ width s (.inr i)) :
    (J.card:ℝ)*V^4 ≤ (X:ℝ)*(X:ℝ)^(19/8+δ) := by
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hw' : 0 < (width s (.inr i):ℝ) := Nat.cast_pos.mpr (width_pos _ _)
  have hv := hb.product.block.2.1
  have hn : 0 < (J.card:ℝ) := lt_trans (by positivity) hb.product.critical.2.1
  obtain ⟨k,hk⟩ := card_pos.mp (Nat.cast_pos.mp hn)
  have ht := hb.product.block.2.2.2 k hk
  have hp : (X:ℝ)^(11/16:ℝ) ≤ 2*V :=
    (Real.rpow_le_rpow_of_exponent_le hx' (by linarith : (11/16:ℝ) ≤ 11/16+δ/2)).trans
      (ht.1.trans ht.2.2.1.2).le
  obtain ⟨L,hl,hs,hc'⟩ := choose_scale hx' hw' hw (hb.upper i) hg
  have he := single_atom hψ hm hx hb.product i hcoef hl hs
  have hr := row_scale hx hv hw' hl hd hw hp hc'
  have hpos := loss_pos (4*X)
  have hpos' := logCost_pos (show 0 < 4*X by omega)
  have hh := hb.product.large
  unfold Large at hh
  dsimp only at hr he
  exact combine (δ := δ) (show 0 < (X:ℝ) by positivity) hn hh hv he hr (by positivity) hbudget

/-- No absolute constant is assumed in the coefficient bound. Its growth
and all logarithmic costs are absorbed for sufficiently large X. -/
theorem quarter_eventually (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ t J V P j (s : Shape (4*X) j),
      FlatBlock ψ X δ t J V P j s → ∀ i : FlatIndex j,
        (X:ℝ)^(1/4:ℝ) ≤ width s (.inr i) →
        (J.card:ℝ)*V^4 ≤ (X:ℝ)*(X:ℝ)^(19/8+δ) := by
  let d := δ/4
  have hd' : 0 < d := by unfold d; positivity
  obtain ⟨C,hC,hc⟩ := rest_bound (show 0 < d/8 by positivity)
  obtain ⟨N,hN⟩ := flat_budget hd' hC (show (0:ℝ) < 1048576 by norm_num)
  have ht := (tendsto_rpow_atTop (show 0 < δ/2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop 128))
  refine ⟨max 1 (max N M),?_⟩
  intro X hX t J V P j s hb i hw
  have hx : 0 < X := by omega
  exact quarter_atom hψ hm hx hd (hM X (by omega)) hb i (by positivity)
    (hc _ _ s _ hb.product.order) (hN X (by omega)) hw

end Goldbach19.Boxes
