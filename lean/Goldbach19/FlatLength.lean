import Goldbach19.FlatProduct

/-! # Uniform control of the zeta and logarithm lengths -/

namespace Goldbach19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Filter

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X Y j : ℕ} {δ η d V P : ℝ} {t : AddCircle (1:ℝ)}
  {J : Finset ℕ} {s : Shape (4*X) j}

private theorem logCost_bound (hd : 0 < d) (hY : 0 < Y) :
    logCost Y ≤ (1 + (2:ℝ)^d / d) * (Y:ℝ)^d := by
  have h1 : (1:ℝ) ≤ (Y:ℝ)^d := Real.one_le_rpow (by exact_mod_cast hY) hd.le
  apply (add_le_add h1 (Real.log_le_rpow_div (show 0 ≤ 2*(Y:ℝ) by positivity) hd)).trans_eq
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  ring

set_option maxRecDepth 4096 in
private theorem flat_budget (hd : 0 < d) {C R : ℝ} (hC : 0 < C) (hR : 0 < R) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      loss (4*X) * (C * (↑(4*X:ℕ):ℝ)^(d/8) * logCost (4*X) * (depth (4*X):ℝ)) * R
        ≤ (X:ℝ)^d := by
  let b := d/8
  have hb : 0 < b := by unfold b; positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨A,hA,ha⟩ := loss_bound hb
  let D := A * C * (1 + (2:ℝ)^b / b) * (1 + 1/b / Real.log 2) * R * ((4:ℝ)^b)^4
  have hp := (tendsto_rpow_atTop (show 0 < d/2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hp.eventually (eventually_ge_atTop D))
  refine ⟨max 1 N,?_⟩
  intro X hX
  have hx : 0 < X := by omega
  have hx' : 0 < (X:ℝ) := by positivity
  have hy : 0 < 4*X := by omega
  have ht : D ≤ (X:ℝ)^(d/2) := hN X (by omega)
  have hu := mul_le_mul_of_nonneg_left (logCost_bound hb hy)
    (show 0 ≤ C * (↑(4*X:ℕ):ℝ)^b by positivity)
  have hv := mul_le_mul hu (depth_bound hb hy) (Nat.cast_nonneg _) (by positivity)
  have hlog := logCost_pos hy
  have hl := mul_le_mul (ha (4*X) hy) hv (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_right hl hR.le).trans
  calc
    _ = D * ((X:ℝ)^b)^4 := by
      push_cast
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hx'.le]
      unfold D
      ring
    _ ≤ (X:ℝ)^(d/2) * ((X:ℝ)^b)^4 := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_add hx']
      congr 1
      unfold b
      push_cast
      ring

theorem absorb_height {x : ℝ} (hx : 1 ≤ x) (hv : 0 < V)
    (hd : d ≤ 1/32) (hδ : 0 < δ) (hx' : 16 ≤ x^(1/32:ℝ))
    (hs : x^(11/16+δ/2) < 2*V) :
    2 * x^d * (x^(2+δ/4) / V^2) ≤ V := by
  have hp := zero_lt_one.trans_le hx
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 8)
  calc
    _ = 16 * x^d * x^(2+δ/4) := by ring
    _ ≤ x^(1/32:ℝ) * x^d * x^(2+δ/4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx' (by positivity)) (by positivity)
    _ ≤ (x^(11/16+δ/2))^3 := by
      rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_mul_natCast hp.le]
      apply Real.rpow_le_rpow_of_exponent_le hx
      push_cast
      linarith
    _ ≤ (2*V)^3 := pow_le_pow_left₀ (by positivity) hs.le _
    _ = _ := by ring

theorem flat_arithmetic {A D x W N L : ℝ} (hx : 0 < x) (hv : 0 < V)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hw : 0 ≤ W) (hL : 0 ≤ L)
    (hn : N * W ≤ D * L)
    (h : V ≤ A * (10*N + 4*(D * (4*x) + 4*x) / (V^2 / (x^(δ/4) * (4*x)))))
    (ha : A * (64*(D+1)) ≤ x^d)
    (hz : 2 * x^d * (x^(2+δ/4) / V^2) ≤ V) (he : 2*x^d ≤ x^η) :
    W * V ≤ L * x^η := by
  let Z := x^(2+δ/4) / V^2
  have heq : 4*(D * (4*x) + 4*x) / (V^2 / (x^(δ/4) * (4*x))) = 64*(D+1) * Z := by
    unfold Z
    rw [Real.rpow_add hx,Real.rpow_two,div_div_eq_mul_div]
    ring
  rw [heq] at h
  have hl : 10 * (N*W) ≤ 64*(D+1) * L := by
    linarith only [hn, mul_nonneg hD hL,hL]
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hf : W * V ≤ x^d * (L + W * Z) := calc
    _ ≤ W * (A * (10*N + 64*(D+1)*Z)) := mul_le_mul_of_nonneg_left h hw
    _ = A * (10 * (N*W) + 64*(D+1)*(W*Z)) := by ring
    _ ≤ A * (64*(D+1) * L + 64*(D+1)*(W*Z)) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hl _) hA
    _ = A * (64*(D+1)) * (L + W*Z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ha (by positivity)
  change 2 * x^d * Z ≤ V at hz
  apply le_trans _ (mul_le_mul_of_nonneg_left he hL)
  linarith only [hf,mul_le_mul_of_nonneg_left hz hw]

set_option maxRecDepth 4096 in
/-- One threshold works for every observation block, shape and choice of a
zeta or log factor. The loss η is independent of the target loss δ. -/
theorem flat_eventually (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hη : 0 < η) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ X : ℕ, N₀ ≤ X → ∀ t J V P j (s : Shape (4*X) j),
      ProductBlock ψ X δ t J V P j s → ∀ i : FlatIndex j,
        (width s (.inr i):ℝ) * V ≤ (length s:ℝ) * (X:ℝ)^η := by
  let d : ℝ := min (η/2) (1/32)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  obtain ⟨C,hC,hc⟩ := rest_bound (show 0 < d/8 by positivity)
  obtain ⟨N₁,h₁⟩ := flat_budget hd hC (show (0:ℝ) < 64*(2^80+1) by positivity)
  have ht := (tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N₂,h₂⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop 16))
  refine ⟨max 1 (max N₁ N₂),?_⟩
  intro X hX t J V P j s hb i
  have hx : 0 < X := by omega
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hv := hb.block.2.1
  have hJ : J.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_trans (by positivity) hb.critical.2.1))
  obtain ⟨k,hk⟩ := hJ
  have hh := hb.block.2.2.2 k hk
  have hd' : d ≤ 1/32 := min_le_right _ _
  have hx16 : 16 ≤ (X:ℝ)^d := h₂ X (by omega)
  have hz := absorb_height hx' hv hd' hδ
    (hx16.trans (Real.rpow_le_rpow_of_exponent_le hx' hd')) (hh.1.trans hh.2.2.1.2)
  obtain ⟨N,hn,hn',hNW,hZ⟩ := rest_range s hb.order hb.upper (.inr i)
  have hb' : 0 < C * (↑(4*X:ℕ):ℝ)^(d/8) := by positivity
  have hl := flat_large hψ hm hx hb i hb' (hc _ _ s _ hb.order) hn hn' hNW hZ
  rw [← mul_assoc (loss _),height] at hl
  have he : 2 * (X:ℝ)^d ≤ (X:ℝ)^η := calc
    _ ≤ (X:ℝ)^d * (X:ℝ)^d := mul_le_mul_of_nonneg_right (by linarith only [hx16]) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add (by positivity : 0 < (X:ℝ))]
      exact Real.rpow_le_rpow_of_exponent_le hx' (by linarith [show d ≤ η/2 from min_le_left _ _])
  have hp := loss_pos (4*X)
  have hq := logCost_pos (show 0 < 4*X by positivity)
  exact flat_arithmetic (by positivity) hv (by positivity) (by positivity)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hNW) hl (h₁ X (by omega)) hz he

end Goldbach19.Boxes
