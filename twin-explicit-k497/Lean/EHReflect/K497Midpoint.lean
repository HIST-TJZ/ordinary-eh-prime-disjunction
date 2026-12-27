import EHReflect.K497TaylorHalf
noncomputable section
namespace EHReflect.Resolution.K497
open Grid Leibniz Set MeasureTheory
set_option maxHeartbeats 2000000
theorem square_int_mid {a b : ℝ} :
    (∫ t in a..b,(t-(a+b)/2)^2)=(b-a)^3/12 := by
  have hd (t : ℝ) : HasDerivAt (fun z=>(z-(a+b)/2)^3/3) ((t-(a+b)/2)^2) t := by
    convert (((hasDerivAt_id' t).sub_const ((a+b)/2)).pow 3).div_const 3 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hd t)
    ((continuous_id.sub continuous_const).pow 2 |>.intervalIntegrable a b)]
  ring
theorem linear_int_mid {a b : ℝ} :
    (∫ t in a..b,t-(a+b)/2)=0 := by
  have hd (t : ℝ) : HasDerivAt (fun z=>(z-(a+b)/2)^2/2) (t-(a+b)/2) t := by
    convert (((hasDerivAt_id' t).sub_const ((a+b)/2)).pow 2).div_const 2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hd t)
    ((continuous_id.sub continuous_const).intervalIntegrable a b)]
  ring
theorem midpoint_int {F : ℝ→ℝ} (hF : HasTower F) {B a b : ℝ}
    (hB : ∀ z∈Icc (0:ℝ) 1, |D 2 F z|≤B)
    (ha : 0≤a) (hb : b≤1) (hab : a≤b) :
    |(∫ t in a..b,F t)-(b-a)*F ((a+b)/2)|≤B*(b-a)^3/24 := by
  let c := (a+b)/2
  have hc : c∈Icc (0:ℝ) 1 := ⟨by dsimp [c];linarith,by dsimp [c];linarith⟩
  let E := fun t=>F t-(F c+deriv F c*(t-c))
  have hE : Continuous E := (towerCont hF 0).sub (continuous_const.add
    (continuous_const.mul (continuous_id.sub continuous_const)))
  have hP : Continuous (fun t=>F c+deriv F c*(t-c)) := continuous_const.add
    (continuous_const.mul (continuous_id.sub continuous_const))
  have hI : (∫ t in a..b,E t)=(∫ t in a..b,F t)-(b-a)*F c := by
    unfold E
    rw [intervalIntegral.integral_sub ((show Continuous F from towerCont hF 0).intervalIntegrable (μ:=volume) a b) (hP.intervalIntegrable a b)]
    rw [intervalIntegral.integral_add ((continuous_const : Continuous (fun _ : ℝ=>F c)).intervalIntegrable (μ:=volume) a b)
      ((continuous_const.mul (continuous_id.sub continuous_const) : Continuous (fun t=>deriv F c*(t-c))).intervalIntegrable (μ:=volume) a b),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul]
    change _ - ((b-a) • F c+deriv F c*(∫ t in a..b,t-(a+b)/2))=_
    rw [linear_int_mid,mul_zero,add_zero,smul_eq_mul]
  rw [← hI]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  have H : Continuous (fun t=>B/2*(t-c)^2) := continuous_const.mul ((continuous_id.sub continuous_const).pow 2)
  have h := intervalIntegral.integral_mono_on hab (hE.abs.intervalIntegrable (μ:=volume) a b) (H.intervalIntegrable (μ:=volume) a b)
      (fun t ht=>by exact taylor_half hF hB hc ⟨ha.trans ht.1,ht.2.trans hb⟩)
  rw [intervalIntegral.integral_const_mul] at h
  change _≤B/2*(∫ t in a..b,(t-(a+b)/2)^2) at h
  rw [square_int_mid] at h
  exact h.trans_eq (by ring)
#print axioms midpoint_int
end EHReflect.Resolution.K497
