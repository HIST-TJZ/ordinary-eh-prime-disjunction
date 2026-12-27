import EHReflect.K497AtomList
import EHReflect.K497WideReference
noncomputable section
namespace EHReflect.Resolution.K497
open Real Set Leibniz
set_option maxHeartbeats 2000000
def expUpper (k : ℕ) (r : ℚ) : ℚ :=
  ((27182818286:ℚ)/10^10)^k*(1+r+r^2/2+r^3/6+r^4/24+r^5/120+r^6/720+1/4000)
theorem expUpper_ge {k : ℕ} {r : ℚ} (hr : 0≤r) (hr' : r≤1) :
    Real.exp ((k:ℝ)+(r:ℝ))≤(expUpper k r:ℝ) := by
  have hp : 0≤(r:ℝ) := by exact_mod_cast hr
  have hpr : (r:ℝ)≤1 := by exact_mod_cast hr'
  have hh := Real.exp_approx_end 6 7 (r:ℝ) rfl (abs_le.mpr ⟨by linarith only [hp],hpr⟩)
  norm_num [Real.expNear,Finset.sum_range_succ,Nat.factorial] at hh
  have hR : (|((r:ℝ))|)^7/5040*(8/7)≤1/4000 := by
    rw [abs_of_nonneg hp]
    have h := pow_le_one₀ hp hpr (n:=7)
    linarith only [h]
  have hsmall := (abs_le.mp (hh.trans hR)).2
  have hbig : Real.exp k≤((27182818286:ℝ)/10^10)^k := by
    rw [←Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  unfold expUpper
  push_cast
  rw [Real.exp_add]
  exact mul_le_mul hbig (by linarith only [hsmall]) (Real.exp_pos _).le (by positivity)
theorem logistic_value {x : ℝ} (hx : 0<x) (hx' : x<1) :
    Real.smoothTransition x=1/(1+Real.exp (x⁻¹-(1-x)⁻¹)) := by
  unfold Real.smoothTransition
  rw [expNegInvGlue,expNegInvGlue,if_neg hx.not_le,if_neg (by linarith : ¬ 1-x≤0),Real.exp_sub,Real.exp_neg,Real.exp_neg]
  field_simp [(Real.exp_pos x⁻¹).ne',(Real.exp_pos (1-x)⁻¹).ne']
theorem logistic_deriv {x : ℝ} (hx : 0<x) (hx' : x<1) :
    deriv Real.smoothTransition x=(x⁻¹^2+(1-x)⁻¹^2)*Real.exp (x⁻¹-(1-x)⁻¹)/(1+Real.exp (x⁻¹-(1-x)⁻¹))^2 := by
  rw [Sharp.formula,expNegInvGlue,expNegInvGlue,if_neg hx.not_le,if_neg (by linarith : ¬ 1-x≤0),Real.exp_sub,Real.exp_neg,Real.exp_neg]
  field_simp [(Real.exp_pos x⁻¹).ne',(Real.exp_pos (1-x)⁻¹).ne']
  ring
theorem logistic_dec {u v : ℝ} (hu : 1≤u) (huv : u≤v) :
    v/(1+v)^2≤u/(1+u)^2 := by
  apply (div_le_div_iff₀ (by have : 0<v := (by norm_num : (0:ℝ)<1).trans_le (hu.trans huv);positivity) (by have : 0<u := (by norm_num : (0:ℝ)<1).trans_le hu;positivity)).mpr
  have h := mul_nonneg (sub_nonneg.mpr huv) (show 0≤u*v-1 from sub_nonneg.mpr (by nlinarith only [hu,huv,mul_nonneg (sub_nonneg.mpr hu) (show 0≤v-1 by linarith)]))
  nlinarith only [h]

def pBounds (k : ℕ) (r : ℚ) : ℚ×ℚ :=
  (1/(1+expUpper k r),1/(1+expLower k r))
def dBounds (x : ℚ) (k : ℕ) (r : ℚ) : ℚ×ℚ :=
  let A := x⁻¹^2+(1-x)⁻¹^2
  (A*expUpper k r/(1+expUpper k r)^2,A*expLower k r/(1+expLower k r)^2)
theorem point_bounds {x : ℚ} (hx : 0<x) (hx' : x≤1/2) {k : ℕ} {r : ℚ}
    (hr : 0≤r) (hr' : r≤1) (he : (k:ℚ)+r=x⁻¹-(1-x)⁻¹)
    (hlo : 1≤expLower k r) :
    (pBounds k r).1≤Real.smoothTransition (x:ℝ) ∧ Real.smoothTransition (x:ℝ)≤(pBounds k r).2 ∧
    (dBounds x k r).1≤deriv Real.smoothTransition (x:ℝ) ∧ deriv Real.smoothTransition (x:ℝ)≤(dBounds x k r).2 := by
  have he' : (k:ℝ)+(r:ℝ)=(x:ℝ)⁻¹-(1-(x:ℝ))⁻¹ := by exact_mod_cast he
  have hx0 : 0<(x:ℝ) := by exact_mod_cast hx
  have hx1 : (x:ℝ)<1 := by exact_mod_cast (show x<1 by linarith only [hx'])
  have hU := expUpper_ge hr hr' (k:=k)
  have hL := expLower_le hr (x:=(k:ℝ)+(r:ℝ)) le_rfl
  rw [he'] at hU hL
  have hlo' : 1≤(expLower k r:ℝ) := by exact_mod_cast hlo
  have hmid := hlo'.trans hL
  have hhi := hmid.trans hU
  rw [logistic_value hx0 hx1,logistic_deriv hx0 hx1]
  unfold pBounds dBounds
  push_cast
  refine ⟨one_div_le_one_div_of_le (by linarith only [hmid]) (add_le_add_left hU _),one_div_le_one_div_of_le (by linarith only [hlo']) (add_le_add_left hL _),?_,?_⟩
  · have h := logistic_dec hmid hU
    have ha : 0≤((x:ℝ)⁻¹^2+(1-(x:ℝ))⁻¹^2) := by positivity
    convert mul_le_mul_of_nonneg_left h ha using 1 <;> ring
  · have h := logistic_dec hlo' hL
    have ha : 0≤((x:ℝ)⁻¹^2+(1-(x:ℝ))⁻¹^2) := by positivity
    convert mul_le_mul_of_nonneg_left h ha using 1 <;> ring
#print axioms point_bounds
end EHReflect.Resolution.K497
