import EHReflect.OccupiedConclusion

/-! Separate bounds for the largest marked coordinate and the shorter interval. -/
noncomputable section
namespace EHReflect.Resolution.Margin
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open ShortShift (prices budgetMax faceMax oddMax fixed_boards otherRows)
open Weighted Separate

structure Schedule (m z I p u w q : ℕ) : Prop where
  bulk : 1 ≤ m
  window : 1 ≤ z
  ratio : 50*z+2*I=64*m
  depth : p ≤ 1048576
  limit : u ≤ 3072
  thin : 64*m ≤ u
  index : u+9 ≤ 64*p
  face : 95+q+64*m+50*z ≤ u
  tiny : 172+q+192*m+50*z ≤ 2*u
  square : 333+q+64*m+50*z ≤ w
  odd : 113+q+w+50*z ≤ 64*p
  endpoint : 83+q ≤ 2*I
  coarse : 64*m ≤ 1023
  cuts : I ≤ 150

variable {m z I p u w q L r a i n : ℕ} {ρ : ℝ}

theorem Schedule.ordered (h : Schedule m z I p u w q) : m ≤ p := by
  have := h.index;have := h.thin;omega

theorem Schedule.fine (h : Schedule m z I p u w q) : 1 ≤ p := h.bulk.trans h.ordered

theorem Schedule.coarseWidth (h : Schedule m z I p u w q) :
    rad (posIndex p) ≤ width (2^m) := by
  rw [indexWidth]
  exact (wide p).le (deep m) (by have := h.ordered;omega)

theorem Schedule.sieveWidth (h : Schedule m z I p u w q) : rad (posIndex p) ≤ Weighted.sieve u := by
  rw [indexWidth]
  exact (wide p).le (sieveLo u) (by have := h.index;omega)

theorem Schedule.thread (h : Schedule m z I p u w q) : Four.dy u < 1 := by
  exact pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (by have := h.face;omega : u ≠ 0)

theorem Schedule.tinyWidth (h : Schedule m z I p u w q) : Four.dy u ≤ 1/64 :=
  (upDy u).le ((downOne le_rfl).div (up2 64 6 (by norm_num) (by norm_num)) (by norm_num))
    (by have := h.bulk;have := h.thin;omega)

theorem Schedule.relative (h : Schedule m z I p u w q) :
    width (2^m) ≤ band (2^z) := liftWidth h.ratio h.window

#print axioms Schedule.ordered
#print axioms Schedule.fine
#print axioms Schedule.coarseWidth
#print axioms Schedule.sieveWidth
#print axioms Schedule.tinyWidth
#print axioms Schedule.thread
#print axioms Schedule.relative
end EHReflect.Resolution.Margin
