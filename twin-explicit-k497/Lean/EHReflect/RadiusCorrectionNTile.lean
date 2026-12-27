import EHReflect.RadiusCorrectionN
noncomputable section
namespace EHReflect.Resolution.Lattice
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff
open Weighted Separate
variable {x y : Pair → Parts} {δ ρ : ℝ} {L a r k : ℕ}
theorem coverN (hxy : Facing x y) (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1)
    (hb : 0 < δ) (hb' : δ ≤ ρ) (ha : r ≤ 2^a)
    (d : ℕ) (F : ℝ → ℝ) (z : Pair) (hs : |(x z).sum-1| ≤ 1/2) :
    cut ρ r x F z ≤ (∑ n ∈ ranks r, tile x y δ L a n (Grid.mainN d k F) z) +
      2*Speed.gain ρ (ρ/400) x y (rankSq (Grid.remN d k F)) z := by
  have h₀ := fun n (_ : n ∈ ranks r) => tile_nn hxy δ L a n (Grid.mainN d k F) z
  by_cases hd : z ∈ discarded ρ r x
  · have hz : (x z).length ≠ 0 := by
      intro he
      rw [List.eq_nil_of_length_eq_zero he,List.sum_nil] at hs
      norm_num at hs
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hz
    have hu := hd.1
    have he := hd.2.1
    have hr := hd.2.2
    rw [hn] at he hr
    have hv : n ∈ ranks r := mem_filter.mpr ⟨mem_range.mpr hr,he⟩
    have ht := tile_pays hxy hb hb' hρ hρ' ha (Grid.mainN d k F) hu hn hr
    have hx : z ∈ {w | ρ ≤ least (x w) ∧ ρ/400 ≤ least (y w)} :=
      ⟨hu.trans (hxy z).2.1,by linarith only [hρ.pos,hu,(hxy z).2.2]⟩
    rw [cut,indicator_of_mem hd,Speed.gain,indicator_of_mem hx]
    have hspl : rankSq F (x z) ≤ 2*(Q (Grid.mainN d k F) (x z))^2+2*rankSq (Grid.remN d k F) (x z) := by
      have he : Q (Grid.mainN d k F) (x z) = Q F (x z)-Q (Grid.remN d k F) (x z) := diff_sub _ _ _ _
      rw [he,rankSq,rankSq]
      linarith only [sq_nonneg (Q F (x z)-2*Q (Grid.remN d k F) (x z))]
    exact hspl.trans (add_le_add (ht.trans (single_le_sum h₀ hv)) le_rfl)
  rw [cut,indicator_of_not_mem hd]
  exact add_nonneg (sum_nonneg h₀) (mul_nonneg (by norm_num)
    (Speed.gain_nn _ _ _ _ (fun _ => sq_nonneg _) _))


end EHReflect.Resolution.Lattice

namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff
open Weighted Separate
variable {x y : Pair → Parts} {δ ρ : ℝ} {L a r d Rcap k : ℕ}
theorem twoCoverN (hxy : Facing x y) (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1)
    (hb : 0 < δ) (hb' : δ ≤ ρ) (ha : r ≤ 2^a)
    (hR : 0 < Rcap) (F : ℝ → ℝ) (z : Pair) (hs : |(x z).sum-1| ≤ 1/2) :
    chargeCut ρ r Rcap x F z ≤ (∑ n ∈ ranks r, twoTile x y δ L a n d Rcap (Grid.mainN d k F) z) +
      (2*(Rcap:ℝ))*Speed.gain ρ (ρ/400) x y (rankSq (Grid.remN d k F)) z := by
  have h := Lattice.coverN (k:=k) hxy hρ hρ' hb hb' ha d F z hs
  refine (mul_le_mul_of_nonneg_right h (rad_nn (D:=Rcap) (x z))).trans ?_
  rw [add_mul]
  simp_rw [twoTile_eq,← sum_mul]
  refine add_le_add le_rfl ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rad_le hR _)
    (by norm_num)) (Speed.gain_nn _ _ _ _ (fun _ => sq_nonneg _) _)

theorem twoRowCoverN {β : Type*} {R : Row β Pair}
    (hxy : Facing x y) (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1)
    (hb : 0 < δ) (hb' : δ ≤ ρ) (ha : r ≤ 2^a)
    (hr : R.Pos) (hs : Holds R (fun z => |(x z).sum-1| ≤ 1/2)) (hR : 0 < Rcap) (F : ℝ → ℝ) :
    R.eval (chargeCut ρ r Rcap x F) ≤
      (∑ n ∈ ranks r, R.eval (twoTile x y δ L a n d Rcap (Grid.mainN d k F))) +
      (2*(Rcap:ℝ)) * R.eval (Speed.gain ρ (ρ/400) x y (rankSq (Grid.remN d k F))) := by
  unfold Row.eval
  rw [sum_comm (s:=ranks r),mul_sum (s:=R.tab),← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  by_cases hw : R.w j = 0
  · simp only [hw,zero_mul,mul_zero,add_zero,sum_const_zero,le_refl]
  rw [← mul_sum,mul_left_comm (2*(Rcap:ℝ)),← mul_add]
  exact mul_le_mul_of_nonneg_left (twoCoverN hxy hρ hρ' hb hb' ha hR F _ (hs j hj hw)) (hr j hj)


#print axioms twoCoverN
#print axioms twoRowCoverN

end EHReflect.Resolution.Radius
