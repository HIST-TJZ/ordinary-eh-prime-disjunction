import EHReflect.WeightRates

/-! The switching, coarse, fine and auxiliary exponents are kept independent. -/
noncomputable section
namespace EHReflect.Resolution.Weighted
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

structure Budget (m p t u w G q : ℕ) : Prop where
  bulk : 1 ≤ m
  depth : p ≤ 1048576
  limit : t ≤ 16777216
  thin : 64*m ≤ u
  spacing : t+2 ≤ u
  index : u+9 ≤ 64*p
  face : 6112+q+114*m ≤ t
  tiny : 2974+q+t+242*m ≤ 2*u
  square : 10381+q+u+114*m ≤ w
  odd : 6130+q+t+w+50*m ≤ 64*p
  interior : 6109+q+4*G ≤ 36*m
  endpoint : 6117+q ≤ 7*m

variable {m p t u w G q L r a i n : ℕ} {ρ : ℝ}

theorem Budget.ordered (h : Budget m p t u w G q) : m ≤ p := by
  have := h.index;have := h.thin;omega

theorem Budget.fine (h : Budget m p t u w G q) : 1 ≤ p := h.bulk.trans h.ordered

theorem Budget.coarseWidth (h : Budget m p t u w G q) :
    rad (posIndex p) ≤ width (2^m) := by
  rw [indexWidth]
  exact (wide p).le (deep m) (by have := h.ordered;omega)

theorem Budget.sieveWidth (h : Budget m p t u w G q) : rad (posIndex p) ≤ sieve u := by
  rw [indexWidth]
  exact (wide p).le (sieveLo u) (by have := h.index;omega)

theorem Budget.thread (h : Budget m p t u w G q) : Four.dy t < 1 := by
  exact pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (by have := h.face;omega : t ≠ 0)

theorem Budget.tinyWidth (h : Budget m p t u w G q) : Four.dy u ≤ 1/64 :=
  (upDy u).le ((downOne le_rfl).div (up2 64 6 (by norm_num) (by norm_num)) (by norm_num))
    (by have := h.bulk;have := h.thin;omega)

theorem Budget.rankWidth (h : Budget m p t u w G q) (hr : r ≤ 2^a) (ha : a+8 ≤ 50*m) :
    50*changeWidth (2^m)*(r:ℝ) ≤ 1 := by
  have h₁ := (up2 50 6 (by norm_num) (by norm_num)).mul
    ((wide m).add ((upBase le_rfl).mul (bandHi m)))
  exact (h₁.mul (up2 r a (by positivity) (by exact_mod_cast hr))).leOne (by
    have := h.bulk;omega)

theorem roughBand (hρ : Down 2 ρ (-L)) (hl : L+10 ≤ 50*m) : 2*band (2^m) ≤ ρ/400 :=
  ((upBase le_rfl).mul (bandHi m)).le
    (hρ.div (up2 400 9 (by norm_num) (by norm_num)) (by norm_num)) (by omega)

#print axioms Budget.ordered
#print axioms Budget.coarseWidth
#print axioms Budget.sieveWidth
#print axioms Budget.thread
#print axioms Budget.tinyWidth
#print axioms Budget.rankWidth
#print axioms roughBand
end EHReflect.Resolution.Weighted
