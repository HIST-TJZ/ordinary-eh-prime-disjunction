import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter Finset
set_option maxHeartbeats 0

def gammaMon (n : ℕ) (x : ℝ) := Real.exp (-x)*x^n

theorem gammaMon_integrable (n : ℕ) : IntegrableOn (gammaMon n) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (show 0<(n:ℝ)+1 by positivity)
  simpa [gammaMon,Real.rpow_natCast] using h

theorem gammaMon_integral (n : ℕ) : ∫ x in Ioi 0, gammaMon n x = (n.factorial:ℝ) := by
  have h := Real.Gamma_eq_integral (show 0<(n:ℝ)+1 by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  simpa [gammaMon,Real.rpow_natCast] using h.symm

def gammaPoly (c : List ℝ) (x : ℝ) : ℝ := ∑ i∈Finset.range c.length, c.getD i 0 * gammaMon i x
def gammaEval (c : List ℝ) : ℝ := ∑ i∈Finset.range c.length, c.getD i 0 * (i.factorial:ℝ)

theorem gammaPoly_integrable (c : List ℝ) : IntegrableOn (gammaPoly c) (Ioi 0) := by
  unfold gammaPoly
  exact integrable_finset_sum _ (fun i _ => (gammaMon_integrable i).const_mul _)

theorem gammaPoly_integral (c : List ℝ) : ∫ x in Ioi 0, gammaPoly c x = gammaEval c := by
  unfold gammaPoly gammaEval
  rw [integral_finset_sum _ (fun i _=>(gammaMon_integrable i).const_mul _)]
  apply sum_congr rfl
  intro i hi
  rw [integral_const_mul,gammaMon_integral]

theorem p1_L2 : ∫ x in Ioi (0:ℝ), Real.exp (-x)*(3-3*x+x^2/2)^2 = 3 := by
  have h : (fun x : ℝ=>Real.exp (-x)*(3-3*x+x^2/2)^2) = gammaPoly [9,-18,12,-3,1/4] := by
    funext x
    norm_num [gammaPoly,gammaMon,sum_range_succ]
    ring
  rw [h,gammaPoly_integral]
  norm_num [gammaEval,sum_range_succ,Nat.factorial]

theorem p2_L2 : ∫ x in Ioi (0:ℝ), Real.exp (-x)*(6*x-4*x^2+x^3/2)^2 = 12 := by
  have h : (fun x : ℝ=>Real.exp (-x)*(6*x-4*x^2+x^3/2)^2) = gammaPoly [0,0,36,-48,22,-4,1/4] := by
    funext x
    norm_num [gammaPoly,gammaMon,sum_range_succ]
    ring
  rw [h,gammaPoly_integral]
  norm_num [gammaEval,sum_range_succ,Nat.factorial]

theorem dp1_L2 : ∫ x in Ioi (0:ℝ), Real.exp (-x)*(-6+4*x-x^2/2)^2 = 14 := by
  have h : (fun x : ℝ=>Real.exp (-x)*(-6+4*x-x^2/2)^2) = gammaPoly [36,-48,22,-4,1/4] := by
    funext x
    norm_num [gammaPoly,gammaMon,sum_range_succ]
    ring
  rw [h,gammaPoly_integral]
  norm_num [gammaEval,sum_range_succ,Nat.factorial]

theorem d2p2_L2 : ∫ x in Ioi (0:ℝ), Real.exp (-x)*(-20+25*x-7*x^2+x^3/2)^2 = 106 := by
  have h : (fun x : ℝ=>Real.exp (-x)*(-20+25*x-7*x^2+x^3/2)^2) = gammaPoly [400,-1000,905,-370,74,-7,1/4] := by
    funext x
    norm_num [gammaPoly,gammaMon,sum_range_succ]
    ring
  rw [h,gammaPoly_integral]
  norm_num [gammaEval,sum_range_succ,Nat.factorial]

theorem d2r3_L2 : ∫ x in Ioi (0:ℝ), Real.exp (-x)*(1-2*x+x^2/2)^2 = 1 := by
  have h : (fun x : ℝ=>Real.exp (-x)*(1-2*x+x^2/2)^2) = gammaPoly [1,-4,5,-2,1/4] := by
    funext x
    norm_num [gammaPoly,gammaMon,sum_range_succ]
    ring
  rw [h,gammaPoly_integral]
  norm_num [gammaEval,sum_range_succ,Nat.factorial]

#print axioms p1_L2
#print axioms p2_L2
#print axioms dp1_L2
#print axioms d2p2_L2
#print axioms d2r3_L2
end EHReflect.K91Mixed
