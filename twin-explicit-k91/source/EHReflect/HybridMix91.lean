import EHReflect.HybridConvThird91
noncomputable section
namespace EHReflect.Arithmetic.Hybrid91
open Set MeasureTheory Filter Topology
open scoped ContDiff Convolution
open Resolution.Base224 (ε ε_pos)
open Resolution.BaseBump224 (κ κ_nn κ_int κ_mass κ_zero κ_compact κ_smooth)

def kernel (lam' t : ℝ) := κ t*Real.exp (-lam'*t)
def mix (lam' : ℝ) (f : ℝ→ℝ) := kernel lam' ⋆ f

theorem kernel_smooth (lam' : ℝ) : ContDiff ℝ ∞ (kernel lam') :=
  κ_smooth.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
theorem kernel_compact (lam' : ℝ) : HasCompactSupport (kernel lam') := by
  apply HasCompactSupport.intro (K:=Icc (-ε) ε) isCompact_Icc
  intro x hx
  unfold kernel
  rw [κ_zero,zero_mul]
  by_contra! hh
  exact hx ⟨(abs_lt.mp hh).1.le,(abs_lt.mp hh).2.le⟩
theorem kernel_int (lam' : ℝ) : Integrable (kernel lam') :=
  (kernel_smooth lam').continuous.integrable_of_hasCompactSupport (kernel_compact lam')
theorem kernel_norm (lam' : ℝ) (hlam : 0≤lam') :
    (∫ t,kernel lam' t)≤Real.exp (lam'*ε) := by
  have he : Real.exp (lam'*ε)=∫ t,κ t*Real.exp (lam'*ε) := by rw [integral_mul_const,κ_mass,one_mul]
  rw [he]
  apply integral_mono (kernel_int _) (κ_int.mul_const _)
  intro t
  change κ t*Real.exp (-lam'*t)≤κ t*Real.exp (lam'*ε)
  by_cases ht : ε≤|t|
  · rw [κ_zero ht,zero_mul,zero_mul]
  · apply mul_le_mul_of_nonneg_left _ (κ_nn _)
    apply Real.exp_le_exp.mpr
    have hh := (abs_lt.mp (lt_of_not_ge ht)).1
    nlinarith only [mul_le_mul_of_nonneg_left hh.le hlam]

theorem mix_int_at {f : ℝ→ℝ} (hf : LocallyIntegrable f volume) (lam' x : ℝ) :
    Integrable (fun t=>κ t*Real.exp (-lam'*t)*f (x-t)) :=
  (kernel_compact lam').convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (kernel_smooth lam').continuous hf x

theorem mix_cont {f : ℝ→ℝ} (hf : LocallyIntegrable f volume) (lam' : ℝ) :
    Continuous (mix lam' f) :=
  ((kernel_compact lam').contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (kernel_smooth lam') hf).continuous

theorem mix_nn {f : ℝ→ℝ} (hf : ∀ x,0≤f x) (lam' x : ℝ) : 0≤mix lam' f x :=
  integral_nonneg fun t=>mul_nonneg (mul_nonneg (κ_nn _) (Real.exp_pos _).le) (hf _)

theorem mix_jensen {f : ℝ→ℝ} (hf : LocallyIntegrable f volume)
    (hf2 : LocallyIntegrable (fun x=>(f x)^2) volume) (lam' x : ℝ) :
    (mix lam' f x)^2≤mix (2*lam') (fun x=>(f x)^2) x := by
  let c := mix lam' f x
  let g := fun t=>Real.exp (-lam'*t)*f (x-t)
  have hi : Integrable (fun t=>κ t*g t) := by simpa only [g,mul_assoc] using mix_int_at hf lam' x
  have hh : (fun t=>κ t*(g t)^2)=(fun t=>κ t*Real.exp (-(2*lam')*t)*(f (x-t))^2) := by
    funext t
    rw [show (-(2*lam')*t)=(-lam'*t)+(-lam'*t) by ring,Real.exp_add]
    unfold g
    ring
  have hj : Integrable (fun t=>κ t*(g t)^2) := hh ▸ mix_int_at hf2 (2*lam') x
  have he : (fun t=>κ t*(g t-c)^2)=(fun t=>κ t*(g t)^2-(2*c)*(κ t*g t)+c^2*κ t) := by
    funext t;ring
  have hnn : 0≤∫ t,κ t*(g t-c)^2 := integral_nonneg fun t=>mul_nonneg (κ_nn _) (sq_nonneg _)
  have hm : Integrable (fun t=>2*c*(κ t*g t)) := hi.const_mul _
  have hk : Integrable (fun t=>c^2*κ t) := κ_int.const_mul _
  have hsum : (∫ t,κ t*g t^2-2*c*(κ t*g t)+c^2*κ t)=
      (∫ t,κ t*g t^2-2*c*(κ t*g t))+(∫ t,c^2*κ t) := integral_add (hj.sub hm) hk
  have hsub : (∫ t,κ t*g t^2-2*c*(κ t*g t))=
      (∫ t,κ t*g t^2)-(∫ t,2*c*(κ t*g t)) := integral_sub hj hm
  rw [he,hsum,hsub,integral_const_mul,integral_const_mul,κ_mass,mul_one,hh] at hnn
  have hc : (∫ t,κ t*g t)=c := by unfold c mix kernel g;change (∫ t,κ t*(Real.exp (-lam'*t)*f (x-t)))=(∫ t,κ t*Real.exp (-lam'*t)*f (x-t));simp only [mul_assoc]
  rw [hc] at hnn
  change 0≤mix (2*lam') (fun x=>(f x)^2) x-2*c*c+c^2 at hnn
  change c^2≤_
  nlinarith only [hnn]

theorem mix_energy {f : ℝ→ℝ} (hf : Integrable f) (hf2 : Integrable (fun x=>(f x)^2))
    {lam' : ℝ} (hlam : 0≤lam') :
    Integrable (fun x=>(mix lam' f x)^2) ∧
      (∫ x,(mix lam' f x)^2)≤Real.exp (2*lam'*ε)*(∫ x,(f x)^2) := by
  have hi : Integrable (mix (2*lam') (fun x=>(f x)^2)) :=
    (kernel_int _).integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf2
  have hc : Continuous (mix lam' f) := mix_cont hf.locallyIntegrable _
  have hJ := fun x=>mix_jensen hf.locallyIntegrable hf2.locallyIntegrable lam' x
  have hsq := hi.mono' (hc.pow 2).aestronglyMeasurable (Eventually.of_forall fun x=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact hJ x)
  have hn : 0≤∫ x,(f x)^2 := integral_nonneg fun x=>sq_nonneg _
  refine ⟨hsq,(integral_mono hsq hi hJ).trans ?_⟩
  unfold mix
  rw [integral_convolution _ (kernel_int _) hf2]
  change (∫ t,kernel (2*lam') t)*(∫ x,(f x)^2)≤_
  exact mul_le_mul_of_nonneg_right (kernel_norm _ (by positivity)) hn

#print axioms mix_energy
end EHReflect.Arithmetic.Hybrid91
