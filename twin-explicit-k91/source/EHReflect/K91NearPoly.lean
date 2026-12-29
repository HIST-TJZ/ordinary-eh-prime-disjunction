import EHReflect.K91SmoothedGamma
noncomputable section
namespace EHReflect
open Set Finset Moments

theorem QsymP_two_near_formula91 (u v : ℝ) :
    Q symP91 [u,v]=u*v*(2*cumulative91 symHi91 symCoeff291 symLo91+
      cumulative91 symHi91 symCoeff491 symLo91*(3-6*(u+v)+4*(u+v)^2-2*u*v)) := by
  unfold Q
  simp only [diff_cons,diff_nil,symP91]
  ring

theorem QsymP_two_near_bound91 {u v : ℝ} (hu : 0≤u) (hv : 0≤v)
    (hs : 99/100≤u+v) (hs' : u+v≤101/100) :
    |Q symP91 [u,v]|≤(4/3)*u*v := by
  rw [QsymP_two_near_formula91]
  let C2 := cumulative91 symHi91 symCoeff291 symLo91
  let C4 := cumulative91 symHi91 symCoeff491 symLo91
  let z := 3-6*(u+v)+4*(u+v)^2-2*u*v
  have h2 : 824/1000≤C2 ∧ C2≤825/1000 := symCoeff2_bounds91
  have h4 : -6575/10000≤C4 ∧ C4≤ -657/1000 := symCoeff4_bounds91
  have hprod : 4*u*v≤(u+v)^2 := by nlinarith only [sq_nonneg (u-v)]
  have hzl : 49/100≤z := by
    unfold z
    have H := mul_nonneg (sub_nonneg.mpr hs) (show 0≤(7/2:ℝ)*(u+v+99/100)-6 by linarith only [hs])
    nlinarith only [H,hprod]
  have hzu : z≤103/100 := by
    unfold z
    have H := mul_nonneg (sub_nonneg.mpr hs') (show 0≤4*(u+v+101/100)-6 by linarith only [hs])
    nlinarith only [H,mul_nonneg hu hv]
  have hupper : C4*z≤(-657/1000:ℝ)*(49/100) :=
    (mul_le_mul_of_nonneg_right h4.2 ((by norm_num : (0:ℝ)≤49/100).trans hzl)).trans
      (mul_le_mul_of_nonpos_left hzl (by norm_num))
  have hlower : (-6575/10000:ℝ)*(103/100)≤C4*z :=
    (mul_le_mul_of_nonpos_left hzu (by norm_num)).trans
      (mul_le_mul_of_nonneg_right h4.1 ((by norm_num : (0:ℝ)≤49/100).trans hzl))
  change |u*v*(2*C2+C4*z)|≤_
  have hL : 0≤2*C2+C4*z :=
    (show (0:ℝ)≤2*(824/1000)+(-6575/10000)*(103/100) by norm_num).trans
      (add_le_add (mul_le_mul_of_nonneg_left h2.1 (by norm_num)) hlower)
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hu hv) hL)]
  have H : 2*C2+C4*z≤4/3 :=
    (add_le_add (mul_le_mul_of_nonneg_left h2.2 (by norm_num)) hupper).trans (by norm_num)
  exact (mul_le_mul_of_nonneg_left H (mul_nonneg hu hv)).trans_eq (by ring)

theorem QsymP_three_near91 (u v w : ℝ) :
    Q symP91 [u,v,w]= -12*cumulative91 symHi91 symCoeff491 symLo91*u*v*w*(u+v+w-1) := by
  unfold Q; simp only [diff_cons,diff_nil,symP91];ring

theorem QsymP_three_near_bound91 {u v w e : ℝ} (hu : 0≤u) (hv : 0≤v) (hw : 0≤w)
    (hs : |u+v+w-1|≤e) :
    |Q symP91 [u,v,w]|≤8*e*(u*v*w) := by
  rw [QsymP_three_near91]
  have hC := symCoeff4_bounds91
  have h : |-12*cumulative91 symHi91 symCoeff491 symLo91|≤8 := by
    rw [abs_of_nonneg (by linarith only [hC.2])]
    linarith only [hC.1]
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv,abs_of_nonneg hw]
  have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h hu) hv) hw
  exact (mul_le_mul H hs (abs_nonneg _) (by positivity)).trans_eq (by ring)

#print axioms QsymP_two_near_bound91
#print axioms QsymP_three_near_bound91
end EHReflect
