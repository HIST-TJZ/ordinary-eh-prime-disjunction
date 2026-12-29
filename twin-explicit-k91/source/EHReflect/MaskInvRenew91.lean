import EHReflect.MaskLayer91
import Mathlib.Data.Complex.ExponentialBounds
noncomputable section
namespace EHReflect.MaskRenewal91
open Finset Filter MeasureTheory Set Limit
open scoped Classical
set_option maxHeartbeats 1000000

theorem inv_renew_simple {m : ℕ} {b s : ℝ} (hb : 0<b) (hs : 0<s) (hs' : s≤1) :
    invRenew m b s≤1/b^2 := by
  have h := renew_le (m:=m) hb hs.le hs.le hs'
  have hbnd : invRenew m b s≤(1/b)*renew m b s s := by
    unfold invRenew renew
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    unfold natInt
    rw [←mul_div_assoc,←integral_const_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply integral_mono_ae
    · have ht : STest (i+1) (maxInv b) := by
        refine ⟨(continuous_const.div (continuous_const.max greatest_cont) (fun _=>(hb.trans_le (le_max_left _ _)).ne')).measurable,1/b,by positivity,?_⟩
        intro l _ _
        rw [maxInv,abs_of_nonneg (by positivity : 0≤1/max b (greatest l))]
        exact one_div_le_one_div_of_le hb (le_max_left _ _)
      exact ((density_test hb _).mul ht).integrable hs'
    · exact (((density_test hb _).mul (cap_test s _)).integrable hs').const_mul _
    filter_upwards [simplex_ae i s] with l hl
    have hMax := greatest_bound hl.2.1 hl.2.2 hs.le
    have hcap : cap s l=1 := by simp [cap,hMax]
    rw [hcap,mul_one,mul_comm (1/b)]
    apply mul_le_mul_of_nonneg_left _ (density_nonneg hb _)
    exact one_div_le_one_div_of_le hb (le_max_left _ _)
  exact hbnd.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring))

theorem layer_int {b s : ℝ} (hb : 0<b) (hbs : b≤s) (n : ℕ) :
    IntervalIntegrable (fun x=>natInt n b s (cap x)/x^2) volume b s := by
  have hi := (layer_L1 (s:=s) hb n).integral_prod_left
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hbs]
  change Integrable (fun x=>natInt n b s (cap x)/x^2) (volume.restrict (Ioc b s))
  have he : (fun x=>natInt n b s (cap x)/x^2)=(fun x=>(∫ y,layer b (x,y) ∂simplex n s)/((n+1).factorial:ℝ)) := by
    funext x
    simp [natInt,layer,integral_div]
    ring
  rw [he]
  exact hi.div_const _

theorem layer_total {m : ℕ} {b s : ℝ} (hb : 0<b) (hbs : b≤s) (hs : s≤1) :
    invRenew m b s=renew m b s s/s+∫ x in b..s,renew m b x s/x^2 := by
  unfold invRenew renew
  simp_rw [layer_rank hb hbs hs]
  rw [sum_add_distrib,sum_div,←intervalIntegral.integral_finset_sum (s:=range m)
    (f:=fun n x=>natInt n b s (cap x)/x^2) (fun n _=>layer_int hb hbs n)]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [sum_div]

theorem layer_total_int {m : ℕ} {b s : ℝ} (hb : 0<b) (hbs : b≤s) :
    IntervalIntegrable (fun x=>renew m b x s/x^2) volume b s := by
  have hi:=IntervalIntegrable.sum (range m) (f:=fun n x=>natInt n b s (cap x)/x^2) (fun n _=>layer_int hb hbs n)
  convert hi using 1
  funext x
  simp [renew,sum_div,Finset.sum_apply]

theorem logHalf {s : ℝ} (hs : 0<s) : (∫ x in (s/2)..s,(1:ℝ)/x)=Real.log 2 := by
  rw [integral_one_div_of_pos (by positivity) hs,show s/(s/2)=2 from by field_simp]

theorem logReflect {s : ℝ} (hs : 0<s) : (∫ x in (0:ℝ)..(s/2),(1:ℝ)/(s-x))=Real.log 2 := by
  rw [show (fun x:ℝ=>1/(s-x))=(fun x=>(fun t:ℝ=>1/t) (s-x)) from rfl,
    intervalIntegral.integral_comp_sub_left,sub_zero,show s-s/2=s/2 from by ring,logHalf hs]

theorem inv_renew_bound {m : ℕ} {b s : ℝ} (hb : 0<b) (hs : 0<s) (hs' : s≤1) :
    invRenew m b s≤(12/5)/(b*s) := by
  by_cases hh : s/2≤b
  · refine (inv_renew_simple hb hs hs').trans ?_
    have hpos : 0<b*s := mul_pos hb hs
    apply (div_le_div_iff₀ (sq_pos_of_pos hb) hpos).mpr
    nlinarith [mul_nonneg hb.le (show 0≤2*b-s by linarith)]
  have hbhalf : b<s/2 := lt_of_not_ge hh
  have hbs : b≤s := by linarith
  have hh2 : s/2≤s := by linarith
  have hpos : 0<b*s := mul_pos hb hs
  rw [layer_total hb hbs hs']
  have hmass := div_le_div_of_nonneg_right (renew_le (m:=m) hb hs.le hs.le hs') hs.le
  have hi:=layer_total_int (m:=m) hb hbs
  have hi1 : IntervalIntegrable (fun x=>renew m b x s/x^2) volume b (s/2) :=
    hi.mono_set (by rw [uIcc_of_le hbhalf.le,uIcc_of_le hbs];exact Icc_subset_Icc_right hh2)
  have hi2 : IntervalIntegrable (fun x=>renew m b x s/x^2) volume (s/2) s :=
    hi.mono_set (by rw [uIcc_of_le hh2,uIcc_of_le hbs];exact Icc_subset_Icc_left hbhalf.le)
  have hA : ContinuousOn (fun x:ℝ=>1/(b*s)/(s-x)) (Icc 0 (s/2)) := by
    apply continuous_const.continuousOn.div (continuous_const.sub continuous_id).continuousOn
    intro x hx
    have := hx.2
    change s-x≠0
    linarith
  have hB : ContinuousOn (fun x:ℝ=>1/(b*s)/x) (Icc (s/2) s) := by
    apply continuous_const.continuousOn.div continuous_id.continuousOn
    intro x hx
    have := hx.1
    change x≠0
    linarith
  have hAint := hA.intervalIntegrable_of_Icc (μ:=volume) (show (0:ℝ)≤s/2 by positivity)
  have hA1 : IntervalIntegrable (fun x:ℝ=>1/(b*s)/(s-x)) volume b (s/2) :=
    hAint.mono_set (by rw [uIcc_of_le hbhalf.le,uIcc_of_le (show (0:ℝ)≤s/2 by positivity)];exact Icc_subset_Icc_left hb.le)
  have hA0 : IntervalIntegrable (fun x:ℝ=>1/(b*s)/(s-x)) volume 0 b :=
    hAint.mono_set (by rw [uIcc_of_le hb.le,uIcc_of_le (show (0:ℝ)≤s/2 by positivity)];exact Icc_subset_Icc_right hbhalf.le)
  have hBint := hB.intervalIntegrable_of_Icc (μ:=volume) hh2
  have hI1 : (∫ x in b..(s/2),renew m b x s/x^2)≤∫ x in b..(s/2),1/(b*s)/(s-x) := by
    rw [intervalIntegral.integral_of_le hbhalf.le,intervalIntegral.integral_of_le hbhalf.le]
    apply integral_mono_ae hi1.1 hA1.1
    have hn : ∀ᵐ x ∂volume,x≠s/2 := by rw [ae_iff];simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hn] with x hx hne
    have hxx : 0<x := hb.trans hx.1
    have hcap := renew_cap2 (m:=m) hb hxx.le (lt_of_le_of_ne hx.2 hne) hs'
    exact (div_le_div_of_nonneg_right hcap (sq_nonneg _)).trans_eq (by field_simp [hb.ne',hs.ne',hxx.ne',show s-x≠0 by linarith [hx.2]];ring)
  have hI2 : (∫ x in (s/2)..s,renew m b x s/x^2)≤∫ x in (s/2)..s,1/(b*s)/x := by
    rw [intervalIntegral.integral_of_le hh2,intervalIntegral.integral_of_le hh2]
    apply integral_mono_ae hi2.1 hBint.1
    have hn : ∀ᵐ x ∂volume,x≠s := by rw [ae_iff];simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hn] with x hx hne
    have hxx : 0<x := by linarith [hx.1]
    have hcap := renew_cap (m:=m) hb hxx.le (lt_of_le_of_ne hx.2 hne) hs'
    exact (div_le_div_of_nonneg_right hcap (sq_nonneg _)).trans_eq (by field_simp [hb.ne',hs.ne',hxx.ne'];ring)
  have hA0nn : 0≤∫ x in (0:ℝ)..b,1/(b*s)/(s-x) :=
    intervalIntegral.integral_nonneg hb.le (fun x hx=>div_nonneg (by positivity) (by linarith [hx.2]))
  have hAeq : (∫ x in (0:ℝ)..(s/2),1/(b*s)/(s-x))=Real.log 2/(b*s) := by
    calc
      _ = (1/(b*s))*(∫ x in (0:ℝ)..(s/2),1/(s-x)) := by rw [←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr;intro x hx;dsimp only;ring
      _ = _ := by rw [logReflect hs];ring
  have hBeq : (∫ x in (s/2)..s,1/(b*s)/x)=Real.log 2/(b*s) := by
    calc
      _ = (1/(b*s))*(∫ x in (s/2)..s,1/x) := by rw [←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr;intro x hx;dsimp only;ring
      _ = _ := by rw [logHalf hs];ring
  have hAadd := intervalIntegral.integral_add_adjacent_intervals hA0 hA1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  rw [hsplit.symm]
  have hmass' : renew m b s s/s≤1/(b*s) := hmass.trans_eq (by field_simp [hb.ne',hs.ne'])
  have hlog : Real.log 2≤7/10 := by linarith [Real.log_two_lt_d9]
  have hlog' := div_le_div_of_nonneg_right hlog hpos.le
  have h1 : (∫ x in b..(s/2),renew m b x s/x^2)≤Real.log 2/(b*s) := hI1.trans (by linarith only [hAadd,hAeq,hA0nn])
  have h2 := hI2.trans_eq hBeq
  calc
    _ ≤ 1/(b*s)+(Real.log 2/(b*s)+Real.log 2/(b*s)) := add_le_add hmass' (add_le_add h1 h2)
    _ ≤ 1/(b*s)+(7/10/(b*s)+7/10/(b*s)) := add_le_add_left (add_le_add hlog' hlog') _
    _ = 12/5/(b*s) := by ring
#print axioms inv_renew_bound
end EHReflect.MaskRenewal91
