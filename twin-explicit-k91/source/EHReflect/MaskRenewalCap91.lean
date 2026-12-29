import EHReflect.MaskRenewal91
noncomputable section
namespace EHReflect.MaskRenewal91
open Finset Filter MeasureTheory Set
open scoped Classical
set_option maxHeartbeats 1000000

theorem run_tail {m : ℕ} {b v s : ℝ} (hb : 0<b) (hv : 0≤v) (hs : v≤s) (hs' : s≤1) :
    (∫ x in (0:ℝ)..s,run m b v s x)=∫ x in (0:ℝ)..v,run m b v s x := by
  have hi:=run_int (m:=m) hb hv (hv.trans hs) hs'
  have h0 : (∫ x in v..s,run m b v s x)=0 := by
    calc
      _ = (∫ x in v..s,(0:ℝ)) := ?_
      _ = 0 := by simp
    apply intervalIntegral.integral_congr_ae
    filter_upwards with x hx
    rw [uIoc_of_le hs] at hx
    simp [run,not_le.mpr hx.1]
  have hiv : IntervalIntegrable (run m b v s) volume 0 v :=
    hi.mono_set (by rw [uIcc_of_le hv,uIcc_of_le (hv.trans hs)];exact Icc_subset_Icc_right hs)
  have hvs : IntervalIntegrable (run m b v s) volume v s :=
    hi.mono_set (by rw [uIcc_of_le hs,uIcc_of_le (hv.trans hs)];exact Icc_subset_Icc_left hv)
  linarith [intervalIntegral.integral_add_adjacent_intervals hiv hvs]

theorem renew_cap {m : ℕ} {b v s : ℝ} (hb : 0<b) (hv : 0≤v) (hs : v<s) (hs' : s≤1) :
    renew m b v s≤v/(b*s) := by
  induction m with
  | zero => have h0 : 0<s := by linarith
            simp [renew,div_nonneg hv (mul_nonneg hb.le h0.le)]
  | succ m _ =>
    have hS : 0<s := hv.trans_lt hs
    apply (mul_le_mul_left hS).mp
    rw [recurrence hb hv hS hs',run_tail hb hv hs.le hs']
    have ha : cap v [s]=0 := by simp [cap,greatest,not_le.mpr hs]
    simp only [ha,sieveGate,ite_self,zero_add]
    have hi:=run_int (m:=m) hb hv hS.le hs'
    have hiv : IntervalIntegrable (run m b v s) volume 0 v :=
      hi.mono_set (by rw [uIcc_of_le hv,uIcc_of_le hS.le];exact Icc_subset_Icc_right hs.le)
    have hI := intervalIntegral.integral_mono_on hv hiv
        (continuous_const.intervalIntegrable (μ:=volume) 0 v) (g:=fun _=>(1/b:ℝ)) (fun x hx=>by
      unfold run
      split
      · exact renew_le hb hv (by linarith [hx.2]) (by linarith [hx.1])
      · positivity)
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hI
    refine hI.trans_eq ?_
    field_simp
    ring

theorem renew_cap2 {m : ℕ} {b v s : ℝ} (hb : 0<b) (hv : 0≤v) (hvs : v<s/2) (hs' : s≤1) :
    renew m b v s≤v^2/(b*s*(s-v)) := by
  cases m with
  | zero => have h0 : 0<s := by linarith
            have h1 : 0<s-v := by linarith
            simpa [renew] using (div_nonneg (sq_nonneg v) (mul_nonneg (mul_nonneg hb.le h0.le) h1.le))
  | succ m =>
    have hS : 0<s := by linarith
    have hs : v<s := by linarith
    have hdiff : 0<s-v := sub_pos.mpr hs
    apply (mul_le_mul_left hS).mp
    rw [recurrence hb hv hS hs',run_tail hb hv hs.le hs']
    have ha : cap v [s]=0 := by simp [cap,greatest,not_le.mpr hs]
    simp only [ha,sieveGate,ite_self,zero_add]
    have hi:=run_int (m:=m) hb hv hS.le hs'
    have hiv : IntervalIntegrable (run m b v s) volume 0 v :=
      hi.mono_set (by rw [uIcc_of_le hv,uIcc_of_le hS.le];exact Icc_subset_Icc_right hs.le)
    have hI := intervalIntegral.integral_mono_on hv hiv
        (continuous_const.intervalIntegrable (μ:=volume) 0 v) (g:=fun _=>(v/(b*(s-v)):ℝ)) (fun x hx=>by
      unfold run
      split
      · exact (renew_cap hb hv (by linarith [hx.2]) (by linarith [hx.1])).trans
          (div_le_div_of_nonneg_left hv (mul_pos hb hdiff) (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hb.le))
      · exact div_nonneg hv (mul_pos hb hdiff).le)
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hI
    exact hI.trans_eq (by field_simp [hb.ne',hS.ne',hdiff.ne'];ring)
#print axioms renew_cap
#print axioms renew_cap2
end EHReflect.MaskRenewal91
