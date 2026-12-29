import EHReflect.HybridComponentMix91
import Mathlib.MeasureTheory.Group.Integral
noncomputable section
namespace EHReflect.Arithmetic.Hybrid91
open Set MeasureTheory Filter Topology
open scoped ContDiff Convolution
open Resolution.Base224 (ε)

def Hpos (x : ℝ) := 2*component 20 x-component 40 x
def Hj (j : ℕ) (x : ℝ) := 2*compD 20 j x-compD 40 j x
def Heven (x : ℝ) := Hpos x+Hpos (-x)
def HjEven (j : ℕ) (x : ℝ) := Hj j x+(-1:ℝ)^j*Hj j (-x)

theorem Hpos_eq (x : ℝ) : Hpos x=(taper x-1)*expG x := by unfold Hpos component expG;ring
theorem profile_split {x : ℝ} (hx : 0≤x) : profile x=expG x+Hpos x := by rw [profile_eq hx,Hpos_eq];ring
theorem Hpos_smooth : ContDiff ℝ ∞ Hpos := (contDiff_const.mul (component_smooth _)).sub (component_smooth _)
theorem Heven_smooth : ContDiff ℝ ∞ Heven := Hpos_smooth.add (Hpos_smooth.comp contDiff_id.neg)
theorem Hj0 : Hj 0=Hpos := rfl

theorem Hj_deriv {j : ℕ} (hj : j<3) (x : ℝ) : HasDerivAt (Hj j) (Hj (j+1) x) x := by
  interval_cases j
  · exact (((component_d 20 x).const_mul 2).sub (component_d 40 x))
  · exact (((component_dd 20 x).const_mul 2).sub (component_dd 40 x))
  · exact (((component_ddd 20 x).const_mul 2).sub (component_ddd 40 x))

theorem HjEven_deriv {j : ℕ} (hj : j<3) (x : ℝ) : HasDerivAt (HjEven j) (HjEven (j+1) x) x := by
  have h := Hj_deriv hj x
  have h' := (Hj_deriv hj (-x)).comp x (hasDerivAt_id x).neg
  convert h.add (h'.const_mul ((-1:ℝ)^j)) using 1 <;> simp [HjEven,Function.comp_def,pow_succ] <;> ring

theorem Hj_zero {j : ℕ} (hj : j≤3) {x : ℝ} (hx : x<left-ε) : Hj j x=0 := by
  induction j generalizing x with
  | zero => rw [Hj0,Hpos_eq,taper_one hx.le,sub_self,zero_mul]
  | succ j ih =>
    rw [← (Hj_deriv (by omega : j<3) x).deriv]
    exact Quartic91.deriv_const_left hx (fun t ht=>ih (by omega) ht)

theorem Hj_nonpos_zero {j : ℕ} (hj : j≤3) {x : ℝ} (hx : x≤0) : Hj j x=0 :=
  Hj_zero hj (hx.trans_lt (by norm_num [left,ε]))

theorem Heven_deriv1 : deriv Heven=HjEven 1 := by
  rw [show Heven=HjEven 0 by funext x; simp [Heven,HjEven,Hj0]]
  exact funext fun x=>(HjEven_deriv (by decide : (0:ℕ)<3) x).deriv
theorem Heven_deriv2 : deriv (deriv Heven)=HjEven 2 := by
  rw [Heven_deriv1]
  exact funext fun x=>(HjEven_deriv (by decide : (1:ℕ)<3) x).deriv
theorem Heven_deriv3 : deriv (deriv (deriv Heven))=HjEven 3 := by
  rw [Heven_deriv2]
  exact funext fun x=>(HjEven_deriv (by decide : (2:ℕ)<3) x).deriv

theorem HjEven_sq {j : ℕ} (hj : j≤3) (x : ℝ) :
    (HjEven j x)^2=(Hj j x)^2+(Hj j (-x))^2 := by
  unfold HjEven
  rcases le_or_gt x 0 with hx|hx
  · rw [Hj_nonpos_zero hj hx,zero_pow (by decide : 2≠0),zero_add,mul_pow,← pow_mul]
    have hh : (-1:ℝ)^(j*2)=1 := by rw [Nat.mul_comm,pow_mul];norm_num
    rw [hh,one_mul,zero_add]
  · rw [Hj_nonpos_zero hj (neg_nonpos.mpr hx.le),mul_zero,add_zero,zero_pow (by decide : 2≠0),add_zero]

theorem Heven_energy {j : ℕ} (hj : j≤3) (hi : Integrable (fun x=>(Hj j x)^2)) :
    Integrable (fun x=>(HjEven j x)^2) ∧ (∫ x,(HjEven j x)^2)=2*(∫ x,(Hj j x)^2) := by
  simp_rw [HjEven_sq hj]
  have hh := hi.comp_neg
  refine ⟨hi.add hh,?_⟩
  rw [integral_add hi hh,integral_neg_eq_self (fun x=>(Hj j x)^2) volume]
  ring

-- weighted Cauchy with explicit positive input energy caps; no need to divide by actual zero.
theorem energy_triangle {f g : ℝ→ℝ} {A B : ℝ}
    (hA : 0<A) (hB : 0<B) (hfm : AEStronglyMeasurable f volume) (hgm : AEStronglyMeasurable g volume)
    (hf : Integrable (fun x=>(f x)^2)) (hg : Integrable (fun x=>(g x)^2))
    (ha : (∫ x,(f x)^2)≤A^2) (hb : (∫ x,(g x)^2)≤B^2) :
    Integrable (fun x=>(2*f x-g x)^2) ∧
      (∫ x,(2*f x-g x)^2)≤(2*A+B)^2 := by
  have hpt (x : ℝ) : (2*f x-g x)^2≤(2*A+B)*(2*(f x)^2/A+(g x)^2/B) := by
    apply (mul_le_mul_right (mul_pos hA hB)).mp
    have hsq := sq_nonneg (B*f x+A*g x)
    field_simp [hA.ne',hB.ne']
    nlinarith only [hsq]
  have hfi : Integrable (fun x=>2*(f x)^2/A) := (hf.const_mul 2).div_const _
  have hgi : Integrable (fun x=>(g x)^2/B) := hg.div_const _
  have hdom : Integrable (fun x=>(2*A+B)*(2*(f x)^2/A+(g x)^2/B)) := (hfi.add hgi).const_mul _
  have hm : Integrable (fun x=>(2*f x-g x)^2) := hdom.mono' (((hfm.const_mul 2).sub hgm).pow 2) (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact hpt x)
  refine ⟨hm,(integral_mono hm hdom hpt).trans ?_⟩
  rw [integral_const_mul]
  have he : (∫ x,2*(f x)^2/A+(g x)^2/B)=(∫ x,2*(f x)^2/A)+(∫ x,(g x)^2/B) := integral_add hfi hgi
  rw [he,integral_div,integral_const_mul,integral_div]
  have h₁ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num : 0≤(2:ℝ))) hA.le
  have h₂ := div_le_div_of_nonneg_right hb hB.le
  have h₃ : 2*A^2/A=2*A := by field_simp <;> ring
  have h₄ : B^2/B=B := by field_simp <;> ring
  rw [h₃] at h₁
  rw [h₄] at h₂
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (show 0≤2*A+B by positivity)]

#print axioms Heven_energy
end EHReflect.Arithmetic.Hybrid91
