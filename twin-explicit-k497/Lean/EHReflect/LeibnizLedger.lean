import EHReflect.LeibnizFront

/-! Different powers for the sieve width, window, cut count and fine resolution. -/
noncomputable section
namespace EHReflect.Resolution.Leibniz
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate

structure Account (m z I p t u w G q : ℕ) : Prop where
  bulk : 1 ≤ m
  window : 1 ≤ z
  ratio : 50*z+2*I=64*m
  depth : p ≤ 1048576
  limit : t ≤ 16777216
  thin : 64*m ≤ u
  spacing : t+2 ≤ u
  index : u+9 ≤ 64*p
  face : 306+q+64*m+50*z ≤ t
  tiny : 172+q+t+192*m+50*z ≤ 2*u
  square : 510+q+u+64*m+50*z ≤ w
  odd : 324+q+t+w+50*z ≤ 64*p
  interior : 301+q+4*G+64*m ≤ 100*z
  endpoint : 306+q ≤ I

variable {m z I p t u w G q L r a i n : ℕ} {ρ : ℝ}

theorem Account.ordered (h : Account m z I p t u w G q) : m ≤ p := by
  have := h.index;have := h.thin;omega

theorem Account.fine (h : Account m z I p t u w G q) : 1 ≤ p := h.bulk.trans h.ordered

theorem Account.coarseWidth (h : Account m z I p t u w G q) :
    rad (posIndex p) ≤ width (2^m) := by
  rw [indexWidth]
  exact (wide p).le (deep m) (by have := h.ordered;omega)

theorem Account.sieveWidth (h : Account m z I p t u w G q) : rad (posIndex p) ≤ Weighted.sieve u := by
  rw [indexWidth]
  exact (wide p).le (sieveLo u) (by have := h.index;omega)

theorem Account.thread (h : Account m z I p t u w G q) : Four.dy t < 1 := by
  exact pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (by have := h.face;omega : t ≠ 0)

theorem Account.tinyWidth (h : Account m z I p t u w G q) : Four.dy u ≤ 1/64 :=
  (upDy u).le ((downOne le_rfl).div (up2 64 6 (by norm_num) (by norm_num)) (by norm_num))
    (by have := h.bulk;have := h.thin;omega)

theorem Account.relative (h : Account m z I p t u w G q) :
    width (2^m) ≤ band (2^z) := liftWidth h.ratio h.window

#print axioms Account.ordered
#print axioms Account.fine
#print axioms Account.coarseWidth
#print axioms Account.sieveWidth
#print axioms Account.tinyWidth
#print axioms Account.thread
#print axioms Account.relative
end EHReflect.Resolution.Leibniz
