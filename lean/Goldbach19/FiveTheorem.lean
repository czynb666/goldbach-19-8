import Goldbach19.FiveCount
import Goldbach19.ExcessTable
import Goldbach19.TrimJoinRetained
import Goldbach19.ActualRetained
import Goldbach19.RowContradiction

/-! # The five-factor count

An excess forces a dense sample of an actual prime band. Pruning and
graph selection keep the observation set fixed. The resulting collection
of rich paths violates the sum over denominator rows. -/

namespace Goldbach19.Boxes

open ExtendedModel ArcChoice AddCircle Finset EndpointPowers

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {ψ : ℝ → ℝ} {X j S : ℕ} {δ V P Q T D : ℝ} {J : Finset ℕ}
  {t : AddCircle (1:ℝ)} {s : Shape (4*X) j}

theorem no_dense_table {p : Params} (hx : 0 < X) (hb : Block ψ X δ t J V P)
    (hc : Critical X δ t J V P) (hQ : Q = Real.sqrt (4*(X:ℝ)))
    (h : FiniteScales p Q S J.card (normalized X δ V) P) :
    let K := ⌈1024*(4*(X:ℝ)/S)⌉₊
    Sample.energy (Sample.table J S) (Sample.bin X K t) K <
      2^227*(J.card:ℝ)*(S:ℝ)^2*Q^(-p.u) := by
  intro K
  apply lt_of_not_ge
  intro hW
  have hK : K = ⌈1024*(4*(X:ℝ)/S)⌉₊ := rfl
  have hX : Q^2 = 4*(X:ℝ) := by rw [hQ,Real.sq_sqrt (by positivity)]
  obtain ⟨I,hi,ht⟩ := TrimJoin.retained h hx hb hc hQ hK hW
  obtain ⟨r,hs,hlow⟩ := Actual.retained_row hx hb hc h hX hK hW hi ht
  exact (r.row_small hs.base hs.gap).not_ge hlow

theorem five_bound (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hd : 0 < δ)
    (h : SliceBudget X δ T D) (hb : FiveBlock ψ X δ t J V P j s) :
    (J.card:ℝ)*V^4 ≤ (X:ℝ)*(X:ℝ)^(19/8+δ) := by
  apply le_of_not_gt
  intro he
  obtain ⟨S,p,hp,henergy⟩ := excess_table hψ hm hd h hb he
  have b := hb.narrow.flat.product
  exact (no_dense_table h.pos b.block b.critical rfl hp).not_ge henergy

theorem five_count (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hd : 0 < δ) :
    FiveCount ψ δ := by
  obtain ⟨N,hN⟩ := slice_budget hd
  refine ⟨1/4,by norm_num,N,?_⟩
  intro X hX t J V P j s hb
  obtain ⟨D,h⟩ := hN X hX
  exact (five_bound hψ hm hd h hb).trans_eq (by ring)

end Goldbach19.Boxes
