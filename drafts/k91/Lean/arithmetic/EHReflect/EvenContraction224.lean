import EHReflect.EvenWeak224

noncomputable section
namespace EHReflect.Resolution.EvenContraction224
open Set MeasureTheory Filter Topology
open scoped ContDiff Convolution
open BaseBump224 (κ κ_nn κ_int κ_mass κ_smooth κ_compact κ_even)
open EvenWeak224 (cut cut_int cv cv_smooth cut_formula cv_formula)
open Base224 (ε ε_pos)

theorem cut_sq (f : ℝ→ℝ) : cut (fun t => (f t)^2)=fun t => (cut f t)^2 := by
  funext t
  by_cases h : t∈Icc (-1:ℝ) 1 <;> simp [cut,h]

theorem cut_compact (f : ℝ→ℝ) : HasCompactSupport (cut f) := by
  apply HasCompactSupport.intro (K:=Icc (-1:ℝ) 1) isCompact_Icc
  intro x hx
  rw [cut,indicator_of_not_mem hx]

theorem cv_compact (f : ℝ→ℝ) : HasCompactSupport (cv f) :=
  κ_compact.convolution (ContinuousLinearMap.lsmul ℝ ℝ) (cut_compact f)

theorem cv_sq_int {f : ℝ→ℝ} (hf : Continuous f) : Integrable (fun x => (cv f x)^2) := by
  apply Continuous.integrable_of_hasCompactSupport ((cv_smooth hf).continuous.pow 2)
  apply HasCompactSupport.intro (K:=tsupport (cv f)) (cv_compact f)
  intro x hx
  have h : cv f x=0 := by
    by_contra hh
    exact hx (subset_closure hh)
  simp [h]

theorem conv_int {f : ℝ→ℝ} (hf : Continuous f) (x : ℝ) :
    Integrable (fun t => κ t*cut f (x-t)) := by
  exact κ_compact.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    κ_smooth.continuous (cut_int hf).locallyIntegrable x

theorem cv_jensen {f : ℝ→ℝ} (hf : Continuous f) (x : ℝ) :
    (cv f x)^2≤cv (fun t => (f t)^2) x := by
  let c := cv f x
  have hi := conv_int hf x
  have hj := conv_int (hf.pow 2) x
  have h1 : Integrable (fun t => κ t*(cut f (x-t))^2) := by
    rw [cut_sq] at hj
    exact hj
  have he : (fun t => κ t*(cut f (x-t)-c)^2)=
      (fun t => κ t*(cut f (x-t))^2-(2*c)*(κ t*cut f (x-t))+c^2*κ t) := by
    funext t
    ring
  have hab : 0≤∫ t,κ t*(cut f (x-t)-c)^2 :=
    integral_nonneg fun t => mul_nonneg (κ_nn t) (sq_nonneg _)
  have hm : Integrable (fun t => (2*c)*(κ t*cut f (x-t))) := hi.const_mul _
  have hn : Integrable (fun t => κ t*(cut f (x-t))^2-(2*c)*(κ t*cut f (x-t))) := h1.sub hm
  have ho : Integrable (fun t => c^2*κ t) := κ_int.const_mul _
  have hsum : (∫ t,κ t*(cut f (x-t))^2-(2*c)*(κ t*cut f (x-t))+c^2*κ t)=
      (∫ t,κ t*(cut f (x-t))^2-(2*c)*(κ t*cut f (x-t)))+(∫ t,c^2*κ t) := integral_add hn ho
  have hsub : (∫ t,κ t*(cut f (x-t))^2-(2*c)*(κ t*cut f (x-t)))=
      (∫ t,κ t*(cut f (x-t))^2)-(∫ t,(2*c)*(κ t*cut f (x-t))) := integral_sub h1 hm
  rw [he,hsum,hsub,integral_const_mul,integral_const_mul,κ_mass,mul_one] at hab
  change (0:ℝ)≤(∫ t,κ t*(cut f (x-t))^2)-(2*c)*c+c^2 at hab
  have hh : (∫ t,κ t*(cut f (x-t))^2)=cv (fun t => (f t)^2) x := by
    unfold cv
    rw [cut_sq]
    rfl
  rw [hh] at hab
  change c^2≤_
  nlinarith only [hab]

theorem cv_energy_contract {f : ℝ→ℝ} (hf : Continuous f) :
    (∫ x,(cv f x)^2)≤∫ x,(cut f x)^2 := by
  calc
    _ ≤ ∫ x,cv (fun t => (f t)^2) x :=
      integral_mono (cv_sq_int hf)
        (κ_int.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) (cut_int (hf.pow 2)))
        (cv_jensen hf)
    _ = _ := by
      unfold cv
      rw [integral_convolution _ κ_int (cut_int (hf.pow 2)),κ_mass,cut_sq]
      simp

theorem cut_energy (f : ℝ→ℝ) :
    (∫ x,(cut f x)^2)=∫ x in (-1:ℝ)..1,(f x)^2 := by
  rw [← cut_sq,cut,integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]

theorem cv_energy_bound {f : ℝ→ℝ} (hf : Continuous f) :
    (∫ x,(cv f x)^2)≤∫ x in (-1:ℝ)..1,(f x)^2 :=
  (cv_energy_contract hf).trans_eq (cut_energy f)

theorem cut_parity {f : ℝ→ℝ} {s : ℝ} (hp : ∀ t,f (-t)=s*f t) (t : ℝ) :
    cut f (-t)=s*cut f t := by
  have h : -t∈Icc (-1:ℝ) 1 ↔ t∈Icc (-1:ℝ) 1 := by
    simp only [mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  by_cases ht : t∈Icc (-1:ℝ) 1
  · simp [cut,ht,h.mpr ht,hp]
  · simp [cut,ht,mt h.mp ht]

theorem cv_parity {f : ℝ→ℝ} {s : ℝ} (hp : ∀ t,f (-t)=s*f t) (x : ℝ) :
    cv f (-x)=s*cv f x := by
  change (∫ t,κ t*cut f (-x-t))=s*(∫ t,κ t*cut f (x-t))
  rw [← integral_neg_eq_self (fun t => κ t*cut f (-x-t)),← integral_const_mul]
  congr 1
  funext t
  rw [κ_even,show -x - -t = -(x-t) by ring,cut_parity hp]
  ring

theorem cv_half_bound {f : ℝ→ℝ} {s : ℝ} (hf : Continuous f)
    (hp : ∀ t,f (-t)=s*f t) (hs : s^2=1) :
    (∫ t in (0:ℝ)..1+ε,(cv f t)^2)≤∫ t in (0:ℝ)..1,(f t)^2 := by
  have hc := (cv_smooth hf).continuous
  have hneg : (∫ t in -(1+ε)..(0:ℝ),(cv f t)^2)=∫ t in (0:ℝ)..1+ε,(cv f t)^2 := by
    have hchange := (intervalIntegral.integral_comp_neg (f:=fun t => (cv f t)^2) (a:=0) (b:=1+ε)).symm
    simp only [neg_zero] at hchange
    rw [hchange]
    apply intervalIntegral.integral_congr
    intro t _
    change (cv f (-t))^2=(cv f t)^2
    rw [cv_parity hp,mul_pow,hs,one_mul]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (μ:=volume) ((hc.pow 2).intervalIntegrable (-(1+ε)) 0) ((hc.pow 2).intervalIntegrable 0 (1+ε))
  have hle : (∫ t in -(1+ε)..1+ε,(cv f t)^2)≤∫ t,(cv f t)^2 := by
    rw [intervalIntegral.integral_of_le (by linarith [ε_pos])]
    exact setIntegral_le_integral (cv_sq_int hf) (Eventually.of_forall fun _ => sq_nonneg _)
  have hfneg : (∫ t in (-1:ℝ)..0,(f t)^2)=∫ t in (0:ℝ)..1,(f t)^2 := by
    have hchange := (intervalIntegral.integral_comp_neg (f:=fun t => (f t)^2) (a:=0) (b:=1)).symm
    simp only [neg_zero] at hchange
    rw [hchange]
    apply intervalIntegral.integral_congr
    intro t _
    change (f (-t))^2=(f t)^2
    rw [hp,mul_pow,hs,one_mul]
  have hfadd := intervalIntegral.integral_add_adjacent_intervals
    (μ:=volume) ((hf.pow 2).intervalIntegrable (-1) 0) ((hf.pow 2).intervalIntegrable 0 1)
  have hwhole := cv_energy_bound hf
  linarith only [hneg,hadd,hle,hfneg,hfadd,hwhole]

#print axioms cv_half_bound
end EHReflect.Resolution.EvenContraction224
