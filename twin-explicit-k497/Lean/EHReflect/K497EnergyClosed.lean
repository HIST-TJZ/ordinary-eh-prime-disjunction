import EHReflect.K497EnergyIntegral
import EHReflect.K497EnergyEdges
import EHReflect.K497SplitRateWidth
noncomputable section
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set MeasureTheory

theorem second_mid (j : ℕ) (hj : j=2∨j=3) :
    (∫ x in (1/2:ℝ)..(3/4),(revSecond j x)^2)≤5980221/400 := by
  have h := full_curve_energy j hj
  have he : (∫ x in (1/2:ℝ)..(3/4),(revSecond j x)^2) =
      (1/4:ℝ)*(∫ z in (0:ℝ)..1,(curvaturePoly j z)^2) := by
    calc
      _ = ∫ x in (1/2:ℝ)..(3/4),(curvaturePoly j ((-4)*x+3))^2 := by
        apply intervalIntegral.integral_congr
        intro x hx
        change (revSecond j x)^2 = (curvaturePoly j ((-4)*x+3))^2
        rw [curve_reverse,show (3-(-4*x+3))/4=x by ring]
      _ = _ := by
        rw [intervalIntegral.integral_comp_mul_add (f:=fun z:ℝ=>(curvaturePoly j z)^2) (by norm_num : (-4:ℝ)≠0) 3]
        norm_num [smul_eq_mul]
        rw [intervalIntegral.integral_symm]
        ring
  rw [he]
  linarith only [h]

theorem second_energy_total (j : ℕ) (hj : j=2∨j=3) :
    (∫ x in (0:ℝ)..1,(revSecond j x)^2)≤15999 := by
  have hi (a b : ℝ) := ((revSecond_cont j).pow 2).intervalIntegrable (μ:=volume) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (3/4)) (hi (3/4) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1/2)) (hi (1/2) (3/4))]
  linarith only [second_edge_left hj,second_mid j hj,second_edge_right j]

end EHReflect.Resolution.ABudget
namespace EHReflect.Resolution.K497Integration.Rate
open Arithmetic Short ABudget

theorem energy_closed : EnergyCertificate_split := by
  constructor
  · intro j hj
    exact reverse_energy_base hj
  · intro j hj t ht
    have he := quotient_energy (revFirst_deriv hj) (revSecond_deriv hj) (revSecond_cont j)
      (fun x hx => revSecond_right j x (by linarith)) ht
    exact he.trans (second_energy_total j hj)

#print axioms energy_closed
end EHReflect.Resolution.K497Integration.Rate
