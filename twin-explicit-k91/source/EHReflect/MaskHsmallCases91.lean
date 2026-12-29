import EHReflect.MaskHsmallAbstract91
noncomputable section
namespace EHReflect.MaskFourier91
open MeasureTheory Filter Set Finset
open scoped FourierTransform Complex
set_option maxHeartbeats 200000

def CHgen (S : ℝ) := Econst*(S/3)^2
def CH1gen (S : ℝ) := Econst*(5*S/3)^2

theorem Hsmall_scaled_abstract {u b : ℝ} (hu : 0<u) (N j : ℕ) {H : ℝ→ℝ}
    (hc : Continuous H) (hcC : Continuous (fun x=>(H x:ℂ)))
    (hH : Integrable (fun x=>(H x:ℂ))) (hF : Integrable (𝓕 (fun x=>(H x:ℂ))))
    (hEi : Integrable (fun t=>W t*‖𝓕 (fun x=>(H x:ℂ)) t‖^2))
    {S : ℝ} (hEnergy : (∫ t,W t*‖𝓕 (fun x=>(H x:ℂ)) t‖^2)≤S)
    {c : ℝ} (hcn : 0≤c)
    (hp : ∀ t,(∫ l,‖prodPhase l t‖^4 ∂smallMeasure N u b j)≤c*(D0 t)^2) :
    smallSum N u b j (fun l=>(Q (fun x=>H (x/b)) l)^4)≤c*CHgen S := by
  let D:=fun t=>Real.sqrt c*D0 t
  have hD (t : ℝ) : 0≤D t := mul_nonneg (Real.sqrt_nonneg _) (D0_nn t)
  have hP (t : ℝ) : (∫ l,‖prodPhase l t‖^4 ∂smallMeasure N u b j)≤(D t)^2 := by
    dsimp only [D]
    rw [mul_pow,Real.sq_sqrt hcn]
    exact hp t
  have heD : (fun t=>D t/W t)=(fun t=>Real.sqrt c*(D0 t/W t)) := by funext t;unfold D;ring
  have hDi : Integrable (fun t=>D t/W t) := by rw [heD];exact D0_int.const_mul _
  have hd : (∫ t,D t/W t)≤Real.sqrt c*(Real.sqrt Econst/3) := by
    rw [heD,integral_const_mul]
    exact mul_le_mul_of_nonneg_left D0_bound (Real.sqrt_nonneg _)
  refine (Hsmall_abstract (b:=b) (H:=H) (S:=S) (D:=D) hu N j hc hcC hH hF hEi hEnergy hD hP hDi hd).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt hcn,div_pow,Real.sq_sqrt Econst_pos.le]
  unfold CHgen
  ring

theorem Hsmall_bound_abstract {u b : ℝ} (hu : 0<u) (hb : 0<b) (hb' : b<1) (N j : ℕ) (hj : j≤3)
    {H : ℝ→ℝ} (hc : Continuous H) (hcC : Continuous (fun x=>(H x:ℂ)))
    (hH : Integrable (fun x=>(H x:ℂ))) (hF : Integrable (𝓕 (fun x=>(H x:ℂ))))
    (hEi : Integrable (fun t=>W t*‖𝓕 (fun x=>(H x:ℂ)) t‖^2))
    {S : ℝ} (hEnergy : (∫ t,W t*‖𝓕 (fun x=>(H x:ℂ)) t‖^2)≤S) :
    smallSum N u b j (fun l=>(Q (fun x=>H (x/b)) l)^4)≤
      (if j=0 then CHgen S else if j=1 then CH1gen S else if j=2 then 16*b*CHgen S else 264*b^2*CHgen S) := by
  interval_cases j
  · simp only [if_pos rfl,if_true]
    refine (Hsmall_scaled_abstract (b:=b) (H:=H) (S:=S) (c:=1) hu N 0 hc hcC hH hF hEi hEnergy (by norm_num) (fun t=>?_)).trans_eq (one_mul _)
    rw [one_mul]
    exact phaseProbe0 hu hb hb' N t
  · simp only [show ¬(1:ℕ)=0 by decide,if_false,if_pos rfl,if_true]
    refine (Hsmall_abstract (b:=b) (H:=H) (S:=S) (D:=D1) hu N 1 hc hcC hH hF hEi hEnergy D1_nn (phaseProbe1 hu hb hb' N) D1_int D1_bound).trans_eq ?_
    rw [div_pow,mul_pow,Real.sq_sqrt Econst_pos.le]
    unfold CH1gen
    ring
  · simp only [show ¬(2:ℕ)=0 by decide,show ¬(2:ℕ)=1 by decide,if_false,if_pos rfl,if_true]
    exact Hsmall_scaled_abstract (b:=b) (H:=H) (S:=S) (c:=16*b) hu N 2 hc hcC hH hF hEi hEnergy (by positivity)
      (fun t=>by simpa only [if_pos rfl,if_true] using phaseProbe_mark hu hb hb' N t 1 (Or.inl rfl))
  · simp only [show ¬(3:ℕ)=0 by decide,show ¬(3:ℕ)=1 by decide,show ¬(3:ℕ)=2 by decide,if_false]
    exact Hsmall_scaled_abstract (b:=b) (H:=H) (S:=S) (c:=264*b^2) hu N 3 hc hcC hH hF hEi hEnergy (by positivity)
      (fun t=>by simpa only [show ¬(2:ℕ)=1 by decide,if_false] using phaseProbe_mark hu hb hb' N t 2 (Or.inr rfl))
#print axioms Hsmall_bound_abstract
end EHReflect.MaskFourier91
