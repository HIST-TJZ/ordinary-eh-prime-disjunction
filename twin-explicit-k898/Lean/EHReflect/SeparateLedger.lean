import EHReflect.SeparateCost

/-! Different powers for the sieve width, window, cut count and fine resolution. -/
noncomputable section
namespace EHReflect.Resolution.Separate
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted

structure Ledger (m z I p t u w G q : ℕ) : Prop where
  bulk : 1 ≤ m
  window : 1 ≤ z
  ratio : 50*z+2*I=64*m
  depth : p ≤ 1048576
  limit : t ≤ 16777216
  thin : 64*m ≤ u
  spacing : t+2 ≤ u
  index : u+9 ≤ 64*p
  face : 6112+q+64*m+50*z ≤ t
  tiny : 2974+q+t+192*m+50*z ≤ 2*u
  square : 10381+q+u+64*m+50*z ≤ w
  odd : 6130+q+t+w+50*z ≤ 64*p
  interior : 6107+q+4*G+64*m ≤ 100*z
  endpoint : 6112+q ≤ I

variable {m z I p t u w G q L r a i n : ℕ} {ρ : ℝ}

theorem Ledger.ordered (h : Ledger m z I p t u w G q) : m ≤ p := by
  have := h.index;have := h.thin;omega

theorem Ledger.fine (h : Ledger m z I p t u w G q) : 1 ≤ p := h.bulk.trans h.ordered

theorem Ledger.coarseWidth (h : Ledger m z I p t u w G q) :
    rad (posIndex p) ≤ width (2^m) := by
  rw [indexWidth]
  exact (wide p).le (deep m) (by have := h.ordered;omega)

theorem Ledger.sieveWidth (h : Ledger m z I p t u w G q) : rad (posIndex p) ≤ Weighted.sieve u := by
  rw [indexWidth]
  exact (wide p).le (sieveLo u) (by have := h.index;omega)

theorem Ledger.thread (h : Ledger m z I p t u w G q) : Four.dy t < 1 := by
  exact pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (by have := h.face;omega : t ≠ 0)

theorem Ledger.tinyWidth (h : Ledger m z I p t u w G q) : Four.dy u ≤ 1/64 :=
  (upDy u).le ((downOne le_rfl).div (up2 64 6 (by norm_num) (by norm_num)) (by norm_num))
    (by have := h.bulk;have := h.thin;omega)

theorem Ledger.relative (h : Ledger m z I p t u w G q) :
    width (2^m) ≤ band (2^z) := liftWidth h.ratio h.window

def joint (m z : ℕ) := width (2^m) + 2*band (2^z)

theorem joint_pos (hm : 1 ≤ m) (hz : 1 ≤ z) : 0 < joint m z :=
  add_pos (width_pos (pairGe hm)) (mul_pos (by norm_num) (band_pos (pairGe hz)))

theorem joint_rank (h : 50*z+2*I=64*m) (hr : r ≤ 2^a) (ha : a+8 ≤ 50*z) :
    50*joint m z*(r:ℝ) ≤ 1 := by
  have h₁ := (up2 50 6 (by norm_num) (by norm_num)).mul
    (((wide m).raise (b:=-50*(z:ℤ)) (by omega)).add ((upBase le_rfl).mul (bandHi z)))
  exact (h₁.mul (up2 r a (by positivity) (by exact_mod_cast hr))).leOne (by omega)

#print axioms Ledger.ordered
#print axioms Ledger.fine
#print axioms Ledger.coarseWidth
#print axioms Ledger.sieveWidth
#print axioms Ledger.tinyWidth
#print axioms Ledger.thread
#print axioms Ledger.relative
#print axioms joint_pos
#print axioms joint_rank
end EHReflect.Resolution.Separate
