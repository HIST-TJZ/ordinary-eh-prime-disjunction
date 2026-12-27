import EHReflect.RadiusRank

/-! The extra minimum factor is continuous on every chart. Only the remainder is charged at the largest pointwise price. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate

variable {x y : Pair → Parts} {δ ρ : ℝ} {L a r d : ℕ}

def tile (x y : Pair → Parts) (δ : ℝ) (L a n d : ℕ) (G : ℝ → ℝ) : Pair → ℝ :=
  (4/((n+1).factorial:ℝ)) • marked x y δ n
    (fun t => Grid.tested (Speed.length L a) G t * radius d t)

def chargeCut (ρ : ℝ) (r d : ℕ) (x : Pair → Parts) (F : ℝ → ℝ) (z : Pair) :=
  cut ρ r x F z * radius d (x z)

theorem tile_eq (x y : Pair → Parts) (δ : ℝ) (L a n d : ℕ) (G : ℝ → ℝ) (z : Pair) :
    tile x y δ L a n d G z = Lattice.tile x y δ L a n G z * radius d (x z) := by
  simp only [tile,Lattice.tile,Pi.smul_apply,smul_eq_mul,marked]
  split <;> ring

theorem cover (hxy : Facing x y) (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1)
    (hb : 0 < δ) (hb' : δ ≤ ρ) (ha : r ≤ 2^a)
    (hd : 0 < d) (F : ℝ → ℝ) (z : Pair) (hs : |(x z).sum-1| ≤ 1/2) :
    chargeCut ρ r d x F z ≤ (∑ n ∈ ranks r, tile x y δ L a n d (Grid.main d F) z) +
      (2*(d:ℝ))*Speed.gain ρ (ρ/400) x y (rankSq (Grid.rem d F)) z := by
  have h := Lattice.cover hxy hρ hρ' hb hb' ha d F z hs
  refine (mul_le_mul_of_nonneg_right h (rad_nn (D:=d) (x z))).trans ?_
  rw [add_mul]
  simp_rw [tile_eq,← sum_mul]
  refine add_le_add le_rfl ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rad_le hd _)
    (by norm_num)) (Speed.gain_nn _ _ _ _ (fun _ => sq_nonneg _) _)

theorem row_cover {β : Type*} {R : Row β Pair}
    (hxy : Facing x y) (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1)
    (hb : 0 < δ) (hb' : δ ≤ ρ) (ha : r ≤ 2^a)
    (hr : R.Pos) (hs : Holds R (fun z => |(x z).sum-1| ≤ 1/2)) (hd : 0 < d) (F : ℝ → ℝ) :
    R.eval (chargeCut ρ r d x F) ≤
      (∑ n ∈ ranks r, R.eval (tile x y δ L a n d (Grid.main d F))) +
      (2*(d:ℝ)) * R.eval (Speed.gain ρ (ρ/400) x y (rankSq (Grid.rem d F))) := by
  unfold Row.eval
  rw [sum_comm (s:=ranks r),mul_sum (s:=R.tab),← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  by_cases hw : R.w j = 0
  · simp only [hw,zero_mul,mul_zero,add_zero,sum_const_zero,le_refl]
  rw [← mul_sum,mul_left_comm (2*(d:ℝ)),← mul_add]
  exact mul_le_mul_of_nonneg_left (cover hxy hρ hρ' hb hb' ha hd F _ (hs j hj hw)) (hr j hj)

#print axioms tile_eq
#print axioms cover
#print axioms row_cover

end EHReflect.Resolution.Radius
