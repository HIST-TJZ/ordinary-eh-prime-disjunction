import EHReflect.K91FixedYoung
noncomputable section
namespace EHReflect.Resolution.K91
set_option maxHeartbeats 0
def hEffR184SharpSimple : ℚ := 54325
def IR184SharpSimple : ℚ := 3*hEffR184SharpSimple*A*s^2/b*cap 39 139 s ((201/100*b+2*d)/s) 16 (27/10)
def targetR184SharpSimple : ℚ := (41/1000-IR184SharpSimple-E)*d*(1-3*d)/2
def DoddR184SharpSimple : ℚ := 3*Af*f*(cap 91 0 f 3 26 3*90122+4*26^3*f*12404366)
def focus2R184SharpSimple : ℚ := 32^2*4/rho*(65/4)*DoddR184SharpSimple
theorem targetR184SharpSimple_pos : 0<targetR184SharpSimple := by decide +kernel
theorem final_bill_strict57R184SharpSimple : payUpper57<targetR184SharpSimple := by decide +kernel
theorem opposite_strictR184SharpSimple : focus2R184SharpSimple<1/256 := by decide +kernel
theorem final_fixed_bill57R184SharpSimple {L J R E2 C0 C1 : ℝ}
    (hL : L≤(LUpper:ℝ)) (hJ : J≤(JUpper:ℝ))
    (hE2 : E2≤5334) (hC0 : C0≤5/10^13) (hC1 : C1≤32/10^11)
    (hRef : R≤(17:ℝ)/2*(toll57:ℝ)*(C0/(b:ℝ)+C1)+2/2^80) :
    (3:ℝ)/2*L+3*(W:ℝ)*J+6*R/(W:ℝ)+(face:ℝ)+(70:ℝ)/15*E2*(d:ℝ)*(tau:ℝ)^2/(b:ℝ)^3 <(targetR184SharpSimple:ℝ) := by
  have hR : R≤(RUpper57:ℝ) := by
    have hb : 0<(b:ℝ) := by norm_num [b]
    have ht : 0≤(17:ℝ)/2*(toll57:ℝ) := by norm_num [toll57]
    have he := mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right hC0 hb.le) hC1) ht
    have hm : (RUpper57:ℝ)=(17:ℝ)/2*(toll57:ℝ)*((5/10^13)/(b:ℝ)+32/10^11)+2/2^80 := by norm_num [RUpper57,toll57,b]
    rw [hm]
    linarith only [hRef,he]
  have hs := fixedYoung57_real hJ hR
  have htiny : (70:ℝ)/15*E2*(d:ℝ)*(tau:ℝ)^2/(b:ℝ)^3≤(tiny:ℝ) := by
    unfold tiny
    push_cast
    gcongr <;> norm_num [b,d,tau]
  have hpay : (payUpper57:ℝ)<(targetR184SharpSimple:ℝ) := by exact_mod_cast final_bill_strict57R184SharpSimple
  have he : ((payUpper57:ℚ):ℝ)=(3:ℝ)/2*(LUpper:ℝ)+(ErrUpper57:ℝ)+(face:ℝ)+(tiny:ℝ) := by unfold payUpper57;push_cast;ring
  rw [he] at hpay
  linarith only [hL,hs,htiny,hpay]
#print axioms final_fixed_bill57R184SharpSimple
#print axioms opposite_strictR184SharpSimple
end EHReflect.Resolution.K91
