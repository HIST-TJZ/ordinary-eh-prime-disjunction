import EHReflect.MaskSmallProbe91
noncomputable section
namespace EHReflect.MaskFourier91
open MeasureTheory Filter Set Finset
open scoped FourierTransform Complex
set_option maxHeartbeats 200000

theorem Hsmall_abstract {u b : ℝ} (hu : 0<u) (N j : ℕ) {H : ℝ→ℝ}
    (hc : Continuous H) (hcC : Continuous (fun x=>(H x:ℂ)))
    (hH : Integrable (fun x=>(H x:ℂ))) (hF : Integrable (𝓕 (fun x=>(H x:ℂ))))
    (hEi : Integrable (fun t=>W t*‖𝓕 (fun x=>(H x:ℂ)) t‖^2))
    {S : ℝ} (hEnergy : (∫ t,W t*‖𝓕 (fun x=>(H x:ℂ)) t‖^2)≤S)
    {D : ℝ→ℝ} (hD : ∀t,0≤D t) (hp : ∀ t,(∫ l,‖prodPhase l t‖^4 ∂smallMeasure N u b j)≤(D t)^2)
    (hDi : Integrable (fun t=>D t/W t)) {d : ℝ} (hd : (∫ t,D t/W t)≤d) :
    smallSum N u b j (fun l=>(Q (fun x=>H (x/b)) l)^4)≤S^2*d^2 := by
  haveI := smallMeasure_finite (b:=b) hu N j
  have hl := smallMeasure_length (b:=b) hu N j
  have hEn : 0≤∫ t,W t*‖𝓕 (fun x=>(H x:ℂ)) t‖^2 := integral_nonneg fun t=>mul_nonneg (W_pos t).le (sq_nonneg _)
  have hEs := pow_le_pow_left₀ hEn hEnergy 2
  let q : Parts→ℝ := fun l=>(Q H l)^4
  have hq : Continuous q := (Q_cont hc).pow 4
  have he := smallMeasure_eval (u:=u) (b:=b) (q:=q) hu N j hq
  have he' : ensemble (smallMeasure N u b j) H=smallSum N u b j (fun l=>(Q (fun x=>H (x/b)) l)^4) := by
    unfold ensemble
    change (∫ l,q l ∂smallMeasure N u b j)=_
    rw [he]
    congr 1
    funext l
    simp [q,Function.comp_apply,Q_scale]
  rw [←he']
  refine (ensemble_bound (H:=H) (μ:=smallMeasure N u b j) (N:=N) hl hcC hH hF hEi hD hp hDi).trans ?_
  exact mul_le_mul hEs (pow_le_pow_left₀ (integral_nonneg fun t=>div_nonneg (hD t) (W_pos t).le) hd 2) (sq_nonneg _) (sq_nonneg _)
#print axioms Hsmall_abstract
end EHReflect.MaskFourier91
