import EHReflect.EvenSlope224
import Mathlib.Analysis.SpecialFunctions.Integrals

noncomputable section
namespace EHReflect.Resolution.EvenEnergyRaw224
open Set MeasureTheory Filter Topology intervalIntegral Finset
open scoped ContDiff

def polyEnergy (n : ℕ) (a : ℕ→ℝ) (x : ℝ) := ∑ j∈range n, a j*x^j

theorem integrate_poly (n : ℕ) (a : ℕ→ℝ) :
    (∫ x in (0:ℝ)..1,polyEnergy n a x)=∑ j∈range n, a j/(j+1) := by
  unfold polyEnergy
  rw [intervalIntegral.integral_finset_sum]
  · apply sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul,integral_pow]
    simp
    ring
  · intro j _
    exact (continuous_const.mul (continuous_id.pow j)).intervalIntegrable _ _

def q0 (x : ℝ) := -x^6 + 3*x^4 - 3*x^2 + 1
def a0 (j : ℕ) : ℝ := if j=12 then 1 else if j=10 then -6 else if j=8 then 15 else if j=6 then -20 else if j=4 then 15 else if j=2 then -6 else if j=0 then 1 else 0
theorem energy0 : (∫ x in (0:ℝ)..1,(q0 x)^2)=1024/3003 := by
  have he : (fun x => (q0 x)^2)=polyEnergy 13 a0 := by
    funext x
    simp [polyEnergy,q0,a0,Finset.sum_range_succ]
    ring
  rw [he,integrate_poly]
  norm_num [a0,Finset.sum_range_succ]
#print axioms energy0
def q1 (x : ℝ) := -6*x^5 + 12*x^3 - 6*x
def a1 (j : ℕ) : ℝ := if j=10 then 36 else if j=8 then -144 else if j=6 then 216 else if j=4 then -144 else if j=2 then 36 else 0
theorem energy1 : (∫ x in (0:ℝ)..1,(q1 x)^2)=512/385 := by
  have he : (fun x => (q1 x)^2)=polyEnergy 11 a1 := by
    funext x
    simp [polyEnergy,q1,a1,Finset.sum_range_succ]
    ring
  rw [he,integrate_poly]
  norm_num [a1,Finset.sum_range_succ]
#print axioms energy1
def q2 (x : ℝ) := -30*x^4 + 36*x^2 - 6
def a2 (j : ℕ) : ℝ := if j=8 then 900 else if j=6 then -2160 else if j=4 then 1656 else if j=2 then -432 else if j=0 then 36 else 0
theorem energy2 : (∫ x in (0:ℝ)..1,(q2 x)^2)=512/35 := by
  have he : (fun x => (q2 x)^2)=polyEnergy 9 a2 := by
    funext x
    simp [polyEnergy,q2,a2,Finset.sum_range_succ]
    ring
  rw [he,integrate_poly]
  norm_num [a2,Finset.sum_range_succ]
#print axioms energy2
def q3 (x : ℝ) := -120*x^3 + 72*x
def a3 (j : ℕ) : ℝ := if j=6 then 14400 else if j=4 then -17280 else if j=2 then 5184 else 0
theorem energy3 : (∫ x in (0:ℝ)..1,(q3 x)^2)=2304/7 := by
  have he : (fun x => (q3 x)^2)=polyEnergy 7 a3 := by
    funext x
    simp [polyEnergy,q3,a3,Finset.sum_range_succ]
    ring
  rw [he,integrate_poly]
  norm_num [a3,Finset.sum_range_succ]
#print axioms energy3
def e : ℝ := 1/1024
def denom : ℝ := (1-e^2)^6
theorem budget0 : (1024/3003:ℝ)/((1+e)*denom)≤35/100 := by norm_num [e,denom]
theorem budget1 : (512/385:ℝ)*(1+e)/denom≤134/100 := by norm_num [e,denom]
theorem budget2 : (512/35:ℝ)*(1+e)^3/denom≤147/10 := by norm_num [e,denom]
theorem budget3 : (2304/7:ℝ)*(1+e)^5/denom≤332 := by norm_num [e,denom]
#print axioms budget3
end EHReflect.Resolution.EvenEnergyRaw224
