import EHReflect.K91GammaAbs
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter Finset
set_option maxHeartbeats 0

theorem p1_L1 : IntegrableOn (fun x : ℝ=>Real.exp (-x)*|3-3*x+x^2/2|) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), Real.exp (-x)*|3-3*x+x^2/2|)≤(7/4:ℝ) := by
  have h : (fun x : ℝ=>Real.exp (-x)*(3-3*x+x^2/2)^2) = gammaPoly [9,-18,12,-3,1/4] := by
    funext x
    norm_num [gammaPoly,gammaMon,sum_range_succ]
    ring
  exact gammaAbs_le (p:=fun x=>3-3*x+x^2/2) (by fun_prop) (by norm_num)
    (h.symm ▸ gammaPoly_integrable [9,-18,12,-3,1/4]) p1_L2 (by norm_num)

theorem p2_L1 : IntegrableOn (fun x : ℝ=>Real.exp (-x)*|6*x-4*x^2+x^3/2|) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), Real.exp (-x)*|6*x-4*x^2+x^3/2|)≤(7/2:ℝ) := by
  have h : (fun x : ℝ=>Real.exp (-x)*(6*x-4*x^2+x^3/2)^2) = gammaPoly [0,0,36,-48,22,-4,1/4] := by
    funext x
    norm_num [gammaPoly,gammaMon,sum_range_succ]
    ring
  exact gammaAbs_le (p:=fun x=>6*x-4*x^2+x^3/2) (by fun_prop) (by norm_num)
    (h.symm ▸ gammaPoly_integrable [0,0,36,-48,22,-4,1/4]) p2_L2 (by norm_num)

theorem dp1_L1 : IntegrableOn (fun x : ℝ=>Real.exp (-x)*|-6+4*x-x^2/2|) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), Real.exp (-x)*|-6+4*x-x^2/2|)≤(4:ℝ) := by
  have h : (fun x : ℝ=>Real.exp (-x)*(-6+4*x-x^2/2)^2) = gammaPoly [36,-48,22,-4,1/4] := by
    funext x
    norm_num [gammaPoly,gammaMon,sum_range_succ]
    ring
  exact gammaAbs_le (p:=fun x=>-6+4*x-x^2/2) (by fun_prop) (by norm_num)
    (h.symm ▸ gammaPoly_integrable [36,-48,22,-4,1/4]) dp1_L2 (by norm_num)

theorem d2p2_L1 : IntegrableOn (fun x : ℝ=>Real.exp (-x)*|-20+25*x-7*x^2+x^3/2|) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), Real.exp (-x)*|-20+25*x-7*x^2+x^3/2|)≤(11:ℝ) := by
  have h : (fun x : ℝ=>Real.exp (-x)*(-20+25*x-7*x^2+x^3/2)^2) = gammaPoly [400,-1000,905,-370,74,-7,1/4] := by
    funext x
    norm_num [gammaPoly,gammaMon,sum_range_succ]
    ring
  exact gammaAbs_le (p:=fun x=>-20+25*x-7*x^2+x^3/2) (by fun_prop) (by norm_num)
    (h.symm ▸ gammaPoly_integrable [400,-1000,905,-370,74,-7,1/4]) d2p2_L2 (by norm_num)

theorem d2r3_L1 : IntegrableOn (fun x : ℝ=>Real.exp (-x)*|1-2*x+x^2/2|) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), Real.exp (-x)*|1-2*x+x^2/2|)≤(1:ℝ) := by
  have h : (fun x : ℝ=>Real.exp (-x)*(1-2*x+x^2/2)^2) = gammaPoly [1,-4,5,-2,1/4] := by
    funext x
    norm_num [gammaPoly,gammaMon,sum_range_succ]
    ring
  exact gammaAbs_le (p:=fun x=>1-2*x+x^2/2) (by fun_prop) (by norm_num)
    (h.symm ▸ gammaPoly_integrable [1,-4,5,-2,1/4]) d2r3_L2 (by norm_num)

#print axioms p1_L1
#print axioms d2r3_L1
end EHReflect.K91Mixed
