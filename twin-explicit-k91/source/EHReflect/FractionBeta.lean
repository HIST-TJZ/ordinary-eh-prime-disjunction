import EHReflect.FractionCoefficients
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! A continuous parametrization of the two beta variates. No improper integration is used. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

def denom (r : ℝ) := r^4+(1-r)^4
def V (r : ℝ) := r^4 / denom r
def U (r : ℝ) := 1-V r
def wt (r : ℝ) := (1-r)^2 / denom r
def prim (r : ℝ) := r*(1-r)^3/(4*denom r)

theorem denomPos (r : ℝ) : 0 < denom r := by
  by_cases h : r=0
  · norm_num [h,denom]
  unfold denom
  exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

theorem weights (r : ℝ) : 0 ≤ wt r := div_nonneg (sq_nonneg _) (denomPos r).le

theorem bounds (r : ℝ) : 0 ≤ V r ∧ V r ≤ 1 := by
  unfold V
  have := denomPos r
  exact ⟨by positivity,(div_le_one this).mpr
    (le_add_of_nonneg_right (show 0 ≤ (1-r)^4 by positivity))⟩

theorem boundsU (r : ℝ) : 0 ≤ U r ∧ U r ≤ 1 :=
  ⟨sub_nonneg.mpr (bounds r).2,sub_le_self _ (bounds r).1⟩

theorem denomCont : Continuous denom :=
  (continuous_id'.pow 4).add ((continuous_const.sub continuous_id').pow 4)

theorem Vcont : Continuous V :=
  (continuous_id'.pow 4).div denomCont (fun x => (denomPos x).ne')

theorem Ucont : Continuous U := continuous_const.sub Vcont

theorem wtCont : Continuous wt :=
  ((continuous_const.sub continuous_id').pow 2).div denomCont (fun r => (denomPos r).ne')

theorem denomD (r : ℝ) :
    HasDerivAt denom (4*r^3-4*(1-r)^3) r := by
  have h := ((hasDerivAt_id' r).pow 4).add (((hasDerivAt_id' r).const_sub (1:ℝ)).pow 4)
  convert h using 1
  norm_num
  ring

def speed (r : ℝ) := 4*r^3*(1-r)^3/(denom r)^2

theorem VD (r : ℝ) : HasDerivAt V (speed r) r := by
  have h := ((hasDerivAt_id' r).pow 4).div (denomD r) (denomPos r).ne'
  convert h using 1
  norm_num [speed,denom]
  ring

theorem primD (r : ℝ) :
    HasDerivAt prim (((1-tilt)-V r)*wt r) r := by
  have h := ((hasDerivAt_id' r).mul (((hasDerivAt_id' r).const_sub (1:ℝ)).pow 3)).div
    ((denomD r).const_mul (4:ℝ)) (mul_ne_zero (by norm_num) (denomPos r).ne')
  convert h using 1
  have := denomPos r
  norm_num only [V,wt,tilt,Nat.cast_ofNat,Nat.reduceSub]
  field_simp
  unfold denom
  ring

theorem productD (r : ℝ) : prim r * speed r = V r*(1-V r)*wt r := by
  have := denomPos r
  unfold prim speed V wt
  field_simp
  unfold denom
  ring

@[simp] theorem primZero : prim 0 = 0 := by simp [prim]
@[simp] theorem primOne : prim 1 = 0 := by simp [prim]

#print axioms denomPos
#print axioms weights
#print axioms bounds
#print axioms boundsU
#print axioms denomD
#print axioms VD
#print axioms primD
#print axioms productD
end EHReflect.Fractional
