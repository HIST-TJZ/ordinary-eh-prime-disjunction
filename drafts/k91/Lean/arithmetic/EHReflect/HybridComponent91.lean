import EHReflect.HybridMix91
noncomputable section
namespace EHReflect.Arithmetic.Hybrid91
open Set MeasureTheory Filter Topology
open scoped ContDiff Convolution
open Resolution.BaseBump224 (κ κ_int κ_mass)

def rawComp (lam : ℝ) (j : ℕ) (x : ℝ) :=
  Real.exp (-lam*x) * (match j with
    | 0 => taperRaw x-1
    | 1 => rawD x-lam*(taperRaw x-1)
    | 2 => rawDD x-2*lam*rawD x+lam^2*(taperRaw x-1)
    | 3 => rawDDD x-3*lam*rawDD x+3*lam^2*rawD x-lam^3*(taperRaw x-1)
    | _ => 0)
def component (lam : ℝ) (x : ℝ) := (taper x-1)*Real.exp (-lam*x)
def component1 (lam x : ℝ) := Real.exp (-lam*x)*(deriv taper x-lam*(taper x-1))
def component2 (lam x : ℝ) := Real.exp (-lam*x)*(deriv (deriv taper) x-2*lam*deriv taper x+lam^2*(taper x-1))
def component3 (lam x : ℝ) := Real.exp (-lam*x)*(deriv (deriv (deriv taper)) x-3*lam*deriv (deriv taper) x+3*lam^2*deriv taper x-lam^3*(taper x-1))

theorem exp_deriv (lam x : ℝ) : HasDerivAt (fun t=>Real.exp (-lam*t)) (-lam*Real.exp (-lam*x)) x := by
  convert (Real.hasDerivAt_exp (-lam*x)).comp x ((hasDerivAt_id x).const_mul (-lam)) using 1 <;>
    simp [Function.comp_def] <;> ring

theorem component_smooth (lam : ℝ) : ContDiff ℝ ∞ (component lam) :=
  (taper_smooth.sub contDiff_const).mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

theorem component_d (lam x : ℝ) : HasDerivAt (component lam) (component1 lam x) x := by
  convert (((taper_smooth.differentiable (by simp) x).hasDerivAt.sub_const 1).mul (exp_deriv lam x)) using 1 <;>
    simp only [component,component1] <;> ring
theorem component_dd (lam x : ℝ) : HasDerivAt (component1 lam) (component2 lam x) x := by
  have h := (taper_smooth.differentiable (by simp) x).hasDerivAt
  have h' := ((contDiff_infty_iff_deriv.mp taper_smooth).2.differentiable (by simp) x).hasDerivAt
  convert (exp_deriv lam x).mul (h'.sub ((h.sub_const 1).const_mul lam)) using 1 <;>
    simp only [component1,component2] <;> ring
theorem component_ddd (lam x : ℝ) : HasDerivAt (component2 lam) (component3 lam x) x := by
  have h := (taper_smooth.differentiable (by simp) x).hasDerivAt
  have hD := (contDiff_infty_iff_deriv.mp taper_smooth).2
  have h' := (hD.differentiable (by simp) x).hasDerivAt
  have h'' := ((contDiff_infty_iff_deriv.mp hD).2.differentiable (by simp) x).hasDerivAt
  convert (exp_deriv lam x).mul ((h''.sub (h'.const_mul (2*lam))).add ((h.sub_const 1).const_mul (lam^2))) using 1 <;>
    simp only [component2,component3] <;> ring

theorem rawD_int : Integrable rawD := by
  have h : HasCompactSupport rawD := by
    apply HasCompactSupport.intro (K:=Icc left right) isCompact_Icc
    intro x hx
    by_cases h : x≤left
    · exact rawD_zero_left h
    · exact rawD_zero_right (le_of_not_gt fun h'=>hx ⟨(lt_of_not_ge h).le,h'.le⟩)
  exact rawD_cont.integrable_of_hasCompactSupport h

theorem rawDD_int : Integrable rawDD := by
  have h : HasCompactSupport rawDD := by
    apply HasCompactSupport.intro (K:=Icc left right) isCompact_Icc
    intro x hx
    by_cases h : x≤left
    · exact rawDD_zero_left h
    · exact rawDD_zero_right (le_of_not_gt fun h'=>hx ⟨(lt_of_not_ge h).le,h'.le⟩)
  exact rawDD_cont.integrable_of_hasCompactSupport h

theorem κ_times_int {f : ℝ→ℝ} (hf : LocallyIntegrable f volume) (x : ℝ) :
    Integrable (fun t=>κ t*f (x-t)) :=
  Resolution.BaseBump224.κ_compact.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    Resolution.BaseBump224.κ_smooth.continuous hf x

theorem base_mix (lam x : ℝ) {f : ℝ→ℝ} :
    mix lam (fun t=>Real.exp (-lam*t)*f t) x=Real.exp (-lam*x)*(κ ⋆ f) x := by
  change (∫ t,κ t*Real.exp (-lam*t)*(Real.exp (-lam*(x-t))*f (x-t)))=Real.exp (-lam*x)*(∫ t,κ t*f (x-t))
  rw [← integral_const_mul]
  apply congrArg (fun f : ℝ→ℝ=>∫ t,f t)
  funext t
  rw [show -lam*x=(-lam*t)+(-lam*(x-t)) by ring,Real.exp_add]
  ring

theorem conv_const (x : ℝ) : (κ ⋆ (fun _ : ℝ=>(1:ℝ))) x=1 := by
  change (∫ t,κ t*1)=1
  simp_rw [mul_one]
  exact κ_mass

theorem component_mix0 (lam x : ℝ) : component lam x=mix lam (rawComp lam 0) x := by
  rw [show rawComp lam 0=fun t=>Real.exp (-lam*t)*(taperRaw t-1) from rfl,base_mix]
  unfold component
  have he : (κ ⋆ (fun t=>taperRaw t-1)) x=taper x-1 := by
    change (∫ t,κ t*(taperRaw (x-t)-1))=taper x-1
    simp_rw [mul_sub,mul_one]
    rw [integral_sub (taper_int x) κ_int,taper_formula,κ_mass] <;> ring
  rw [he]
  ring

theorem component_mix1 (lam x : ℝ) : component1 lam x=mix lam (rawComp lam 1) x := by
  rw [show rawComp lam 1=fun t=>Real.exp (-lam*t)*(rawD t-lam*(taperRaw t-1)) from rfl,base_mix]
  unfold component1
  rw [taper_d]
  congr 1
  change (∫ t,κ t*rawD (x-t))-lam*(taper x-1)=∫ t,κ t*(rawD (x-t)-lam*(taperRaw (x-t)-1))
  have ht : Integrable (fun t=>κ t*(taperRaw (x-t)-1)) := by
    simpa only [mul_sub,mul_one] using (taper_int x).sub κ_int
  have hd := κ_times_int rawD_int.locallyIntegrable x
  have he : (fun t=>κ t*(rawD (x-t)-lam*(taperRaw (x-t)-1)))=
     fun t=>κ t*rawD (x-t)-lam*(κ t*(taperRaw (x-t)-1)) := by funext t;ring
  rw [he,integral_sub hd (ht.const_mul _),integral_const_mul]
  simp_rw [mul_sub,mul_one]
  rw [integral_sub (taper_int x) κ_int,taper_formula,κ_mass] <;> ring

#print axioms component_mix1
end EHReflect.Arithmetic.Hybrid91
