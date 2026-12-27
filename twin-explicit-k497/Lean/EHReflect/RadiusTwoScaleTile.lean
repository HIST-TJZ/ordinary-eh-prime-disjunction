import EHReflect.RadiusTwoScaleRank
import EHReflect.RadiusTile

/-! The extra minimum factor is continuous on every chart. Only the remainder is charged at the largest pointwise price. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate

variable {x y : Pair → Parts} {δ ρ : ℝ} {L a r d Rcap : ℕ}

def twoTile (x y : Pair → Parts) (δ : ℝ) (L a n d Rcap : ℕ) (G : ℝ → ℝ) : Pair → ℝ :=
  (4/((n+1).factorial:ℝ)) • marked x y δ n
    (fun t => Grid.tested (Speed.length L a) G t * radius Rcap t)

theorem twoTile_eq (x y : Pair → Parts) (δ : ℝ) (L a n d Rcap : ℕ) (G : ℝ → ℝ) (z : Pair) :
    twoTile x y δ L a n d Rcap G z = Lattice.tile x y δ L a n G z * radius Rcap (x z) := by
  simp only [twoTile,Lattice.tile,Pi.smul_apply,smul_eq_mul,marked]
  split <;> ring

theorem twoCover (hxy : Facing x y) (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1)
    (hb : 0 < δ) (hb' : δ ≤ ρ) (ha : r ≤ 2^a)
    (hR : 0 < Rcap) (F : ℝ → ℝ) (z : Pair) (hs : |(x z).sum-1| ≤ 1/2) :
    chargeCut ρ r Rcap x F z ≤ (∑ n ∈ ranks r, twoTile x y δ L a n d Rcap (Grid.main d F) z) +
      (2*(Rcap:ℝ))*Speed.gain ρ (ρ/400) x y (rankSq (Grid.rem d F)) z := by
  have h := Lattice.cover hxy hρ hρ' hb hb' ha d F z hs
  refine (mul_le_mul_of_nonneg_right h (rad_nn (D:=Rcap) (x z))).trans ?_
  rw [add_mul]
  simp_rw [twoTile_eq,← sum_mul]
  refine add_le_add le_rfl ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rad_le hR _)
    (by norm_num)) (Speed.gain_nn _ _ _ _ (fun _ => sq_nonneg _) _)

theorem twoRowCover {β : Type*} {R : Row β Pair}
    (hxy : Facing x y) (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1)
    (hb : 0 < δ) (hb' : δ ≤ ρ) (ha : r ≤ 2^a)
    (hr : R.Pos) (hs : Holds R (fun z => |(x z).sum-1| ≤ 1/2)) (hR : 0 < Rcap) (F : ℝ → ℝ) :
    R.eval (chargeCut ρ r Rcap x F) ≤
      (∑ n ∈ ranks r, R.eval (twoTile x y δ L a n d Rcap (Grid.main d F))) +
      (2*(Rcap:ℝ)) * R.eval (Speed.gain ρ (ρ/400) x y (rankSq (Grid.rem d F))) := by
  unfold Row.eval
  rw [sum_comm (s:=ranks r),mul_sum (s:=R.tab),← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  by_cases hw : R.w j = 0
  · simp only [hw,zero_mul,mul_zero,add_zero,sum_const_zero,le_refl]
  rw [← mul_sum,mul_left_comm (2*(Rcap:ℝ)),← mul_add]
  exact mul_le_mul_of_nonneg_left (twoCover hxy hρ hρ' hb hb' ha hR F _ (hs j hj hw)) (hr j hj)

#print axioms twoTile_eq
#print axioms twoCover
#print axioms twoRowCover

end EHReflect.Resolution.Radius
