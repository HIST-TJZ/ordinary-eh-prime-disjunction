import EHReflect.K497MarkedCore
import EHReflect.K497K2Integer
import EHReflect.K497K2Mixed
noncomputable section
namespace EHReflect.Resolution.K497
open Radius Grid Leibniz Set Finset Weighted
set_option maxHeartbeats 2000000
theorem k2_raw_bound (s : Bool) (hbill : (k2Bill s:ℝ)/k2den≤ (if s then 119/10 else 385/100)) :
    mixedEnergy D497 (sample D497 (projectedF s)) ≤
      (if s then 119/10 else 385/100)+(if s then 94 else 24)*(if s then 41568 else 2598)/D497 := by
  have hF := projectTower (rawTower s)
  have h := mixed_energy_integral hF (D:=D497) (by decide) (projected_B2 s)
    (show 0≤(if s then 41568 else 2598:ℝ) by cases s <;> norm_num) (projected_Lip s)
  exact h.trans (add_le_add_right ((k2_integral_bound s).trans hbill) _)

theorem broad_marked_closed (hbill : (k2Bill false:ℝ)/k2den≤385/100) :
    (D497:ℝ)^2*(∑ n∈ranks 168,markedMass (n+1) D497 (coeffs D497 10 broad))≤390/100 := by
  have hr := k2_raw_bound false hbill
  have h := corrected_marked broadTower (by decide : 0<D497) 10 168
    (B:=7/1000) (t:=4/1000) (by norm_num) (by norm_num) (fun _ hx=>broad_corr_error hx) hr
  exact h.trans (by norm_num [D497])

theorem reflect_marked_closed (hbill : (k2Bill true:ℝ)/k2den≤119/10) :
    (D497:ℝ)^2*(∑ n∈ranks 168,markedMass (n+1) D497 (coeffs D497 11 reflect))≤1390/100 := by
  have hr := k2_raw_bound true hbill
  rw [←reflect_project] at hr
  have h := corrected_marked reflectTower (by decide : 0<D497) 11 168
    (B:=201/1000) (t:=57/1000) (by norm_num) (by norm_num) (fun _ hx=>reflect_corr_error hx) hr
  exact h.trans (by norm_num [D497])

#print axioms broad_marked_closed
#print axioms reflect_marked_closed
end EHReflect.Resolution.K497
