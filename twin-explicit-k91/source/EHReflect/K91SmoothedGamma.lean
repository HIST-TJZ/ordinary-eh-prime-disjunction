import EHReflect.K91SmoothedProfiles
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter Topology intervalIntegral

theorem symAverageBounds91 {g : ℝ→ℝ} (hg : Continuous g) {L U : ℝ}
    (hl : ∀ a∈Icc symLo91 symHi91,L*symW91 a≤g a)
    (hu : ∀ a∈Icc symLo91 symHi91,g a≤U*symW91 a) :
    L≤cumulative91 symHi91 g symLo91 ∧ cumulative91 symHi91 g symLo91≤U := by
  have hW := (mixWeight_smooth91 symLo91 symHi91).continuous
  have hm : ∫ a in symLo91..symHi91,symW91 a=1 := mixWeight_mass91 symRange91.1
  have h1 := intervalIntegral.integral_mono_on symRange91.1.le
     ((show Continuous (fun a=>L*symW91 a) from continuous_const.mul hW).intervalIntegrable (μ:=volume) _ _) (hg.intervalIntegrable (μ:=volume) _ _) hl
  have h2 := intervalIntegral.integral_mono_on symRange91.1.le
     (hg.intervalIntegrable (μ:=volume) _ _) ((show Continuous (fun a=>U*symW91 a) from continuous_const.mul hW).intervalIntegrable (μ:=volume) _ _) hu
  rw [intervalIntegral.integral_const_mul,hm,mul_one] at h1 h2
  exact ⟨h1,h2⟩

theorem symCoeff2_bounds91 :
    (824:ℝ)/1000≤cumulative91 symHi91 symCoeff291 symLo91 ∧
    cumulative91 symHi91 symCoeff291 symLo91≤825/1000 := by
  apply symAverageBounds91 symCoeff_smooth91.2.2.1.continuous
  · intro a ha
    have hW := mixWeight_nn91 symRange91.1 a
    have hx : 0<1/2-a := by have h:=ha.2; norm_num [symLo91,symHi91] at h; linarith
    have hh : (824:ℝ)/1000 ≤ (71/200)/(1/2-a) := by
      apply (le_div_iff₀ hx).mpr
      have h:=ha.1
      norm_num [symLo91] at h
      linarith
    unfold symCoeff291 symW91 at *
    simpa only [mul_div_assoc,mul_comm] using mul_le_mul_of_nonneg_left hh hW
  · intro a ha
    have hW := mixWeight_nn91 symRange91.1 a
    have hx : 0<1/2-a := by have h:=ha.2; norm_num [symLo91,symHi91] at h; linarith
    have hh : (71/200)/(1/2-a) ≤ (825:ℝ)/1000 := by
      apply (div_le_iff₀ hx).mpr
      have h:=ha.2
      norm_num [symLo91,symHi91] at h
      linarith
    unfold symCoeff291 symW91 at *
    simpa only [mul_div_assoc,mul_comm] using mul_le_mul_of_nonneg_left hh hW

theorem symCoeff4_bounds91 :
    -(6575:ℝ)/10000≤cumulative91 symHi91 symCoeff491 symLo91 ∧
    cumulative91 symHi91 symCoeff491 symLo91≤-(657:ℝ)/1000 := by
  apply symAverageBounds91 symCoeff_smooth91.2.2.2.continuous
  · intro a ha
    have hW := mixWeight_nn91 symRange91.1 a
    have hx : 0<1/2-a := by have h:=ha.2; norm_num [symLo91,symHi91] at h; linarith
    have hxl : 43069/100000≤(1/2-a:ℝ) := by
      have h:=ha.2; norm_num [symLo91,symHi91] at h; linarith
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤43069/100000) hxl 3
    have hh : -(6575:ℝ)/10000≤(-21/400)/(1/2-a)^3 := by
      apply (le_div_iff₀ (by positivity : 0<(1/2-a)^3)).mpr
      nlinarith only [hp]
    unfold symCoeff491 symW91 at *
    simpa only [mul_div_assoc,mul_comm] using mul_le_mul_of_nonneg_left hh hW
  · intro a ha
    have hW := mixWeight_nn91 symRange91.1 a
    have hx : 0<1/2-a := by have h:=ha.2; norm_num [symLo91,symHi91] at h; linarith
    have hxh : (1/2-a:ℝ)≤4307/10000 := by
      have h:=ha.1; norm_num [symLo91] at h; linarith
    have hp := pow_le_pow_left₀ hx.le hxh 3
    have hh : (-21/400)/(1/2-a)^3≤-(657:ℝ)/1000 := by
      apply (div_le_iff₀ (by positivity : 0<(1/2-a)^3)).mpr
      nlinarith only [hp]
    unfold symCoeff491 symW91 at *
    simpa only [mul_div_assoc,mul_comm] using mul_le_mul_of_nonneg_left hh hW

theorem QsymP_two91 (u v : ℝ) (hs : u+v=1) :
    Q symP91 [u,v] = u*v*(2*cumulative91 symHi91 symCoeff291 symLo91+
      cumulative91 symHi91 symCoeff491 symLo91*(1-2*u*v)) := by
  unfold Q
  simp only [diff_cons,diff_nil]
  rw [show (0:ℝ)+v=v by ring,show (0:ℝ)+u=u by ring,hs]
  unfold symP91
  rw [show v=1-u by linarith]
  ring

theorem QsymP_two_bound91 {u v : ℝ} (hu : 0≤u) (hv : 0≤v) (hs : u+v=1) :
    |Q symP91 [u,v]| ≤ (4/3)*u*v := by
  rw [QsymP_two91 u v hs]
  let C2 := cumulative91 symHi91 symCoeff291 symLo91
  let C4 := cumulative91 symHi91 symCoeff491 symLo91
  have h2 : 824/1000≤C2 ∧ C2≤825/1000 := symCoeff2_bounds91
  have h4 : -6575/10000≤C4 ∧ C4≤ -657/1000 := symCoeff4_bounds91
  have hprod : u*v≤1/4 := by nlinarith only [sq_nonneg (u-v),congrArg (fun x:ℝ=>x^2) hs]
  have hc : 1/2≤1-2*u*v := by linarith
  have hc' : 1-2*u*v≤1 := by nlinarith only [mul_nonneg hu hv]
  have hupper : C4*(1-2*u*v)≤(-657/1000:ℝ)*(1/2) := calc
    _ ≤ (-657/1000:ℝ)*(1-2*u*v) := mul_le_mul_of_nonneg_right h4.2 (by linarith)
    _ ≤ _ := mul_le_mul_of_nonpos_left hc (by norm_num)
  have hlower : (-6575/10000:ℝ)≤C4*(1-2*u*v) := calc
    _ ≤ (-6575/10000:ℝ)*(1-2*u*v) := by
      simpa using mul_le_mul_of_nonpos_left hc' (by norm_num : -(6575:ℝ)/10000≤0)
    _ ≤ _ := mul_le_mul_of_nonneg_right h4.1 (by linarith)
  change |u*v*(2*C2+C4*(1-2*u*v))| ≤ _
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hu hv) (by linarith [h2.1,hlower]))]
  have H : 2*C2+C4*(1-2*u*v)≤4/3 := by linarith only [h2.2,hupper]
  exact (mul_le_mul_of_nonneg_left H (mul_nonneg hu hv)).trans_eq (by ring)

theorem QsymP_four91 (u v w z : ℝ) :
    Q symP91 [u,v,w,z]=24*cumulative91 symHi91 symCoeff491 symLo91*u*v*w*z := by
  unfold Q
  simp only [diff_cons,diff_nil]
  unfold symP91
  ring

theorem QsymP_four_bound91 {u v w z : ℝ} (hu : 0≤u) (hv : 0≤v) (hw : 0≤w) (hz : 0≤z) :
    |Q symP91 [u,v,w,z]|≤(1578/100)*u*v*w*z := by
  rw [QsymP_four91]
  have hC := symCoeff4_bounds91
  have hh : |24*cumulative91 symHi91 symCoeff491 symLo91|≤1578/100 := by
    rw [abs_of_nonpos (by linarith only [hC.2])]
    linarith only [hC.1]
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv,abs_of_nonneg hw,abs_of_nonneg hz]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hu) hv) hw) hz

theorem symP_diff_zero91 (l : List ℝ) (a b c d e x : ℝ) :
    diff (a::b::c::d::e::l) symP91 x=0 := by
  induction l generalizing a b c d e x with
  | nil => simp only [diff_cons,diff_nil,symP91]; ring
  | cons f l ih => rw [diff_cons,ih,ih,sub_self]

theorem symMixed_odd91 (l : Parts) (hs : l.sum=1) (ho : Odd l.length) :
    Q symMixed91 l=if l.length=1 then 1/2 else 0 := by
  have hr := Q_reflect l symMixed91
  rw [hs,ho.neg_one_pow] at hr
  have hd := diff_sub l symMixed91 (fun v=>symMixed91 (1-v)) 0
  rw [show (fun v=>symMixed91 v-symMixed91 (1-v))=(fun v:ℝ=>1/2-v) from funext symMixed_reflection91] at hd
  unfold Q at hr ⊢
  rw [hr] at hd
  cases l with
  | nil => simp at ho
  | cons x l =>
    cases l with
    | nil =>
      simp only [diff_cons,diff_nil,List.length_cons,List.length_nil] at *
      simp only [List.sum_cons,List.sum_nil,add_zero] at hs
      rw [if_pos trivial]
      linarith
    | cons y l =>
      rw [diff_affine3] at hd
      rw [if_neg (by simp)]
      linarith

theorem symMixed_even91 (l : Parts) (hs : l.sum=1) (he : Even l.length) :
    Q symMixed91 l=Q symP91 l-2*Q symE91 l := by
  have hh := Q_reflect l symE91
  rw [hs,he.neg_one_pow,one_mul] at hh
  rw [show symMixed91=(fun t=>symP91 t-symE91 t-symE91 (1-t)) from rfl]
  simp only [Q,diff_sub] at hh ⊢
  rw [hh]
  ring

#print axioms QsymP_two_bound91
#print axioms QsymP_four_bound91
#print axioms symP_diff_zero91
#print axioms symMixed_odd91
#print axioms symMixed_even91
end EHReflect
