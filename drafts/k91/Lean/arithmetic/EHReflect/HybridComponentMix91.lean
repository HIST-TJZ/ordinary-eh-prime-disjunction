import EHReflect.HybridComponent91
noncomputable section
namespace EHReflect.Arithmetic.Hybrid91
open Set MeasureTheory Filter Topology
open scoped ContDiff Convolution
open Resolution.BaseBump224 (κ κ_int κ_mass)

theorem taper_remainder (x : ℝ) : (κ ⋆ (fun t=>taperRaw t-1)) x=taper x-1 := by
  change (∫ t,κ t*(taperRaw (x-t)-1))=taper x-1
  simp_rw [mul_sub,mul_one]
  rw [integral_sub (taper_int x) κ_int,taper_formula,κ_mass]
theorem taper_remainder_int (x : ℝ) : Integrable (fun t=>κ t*(taperRaw (x-t)-1)) := by
  simpa only [mul_sub,mul_one] using (taper_int x).sub κ_int

theorem component_mix2 (lam x : ℝ) : component2 lam x=mix lam (rawComp lam 2) x := by
  rw [show rawComp lam 2=fun t=>Real.exp (-lam*t)*(rawDD t-2*lam*rawD t+lam^2*(taperRaw t-1)) from rfl,base_mix]
  unfold component2
  rw [taper_dd,taper_d]
  congr 1
  change (∫ t,κ t*rawDD (x-t))-2*lam*(∫ t,κ t*rawD (x-t))+lam^2*(taper x-1)=
    ∫ t,κ t*(rawDD (x-t)-2*lam*rawD (x-t)+lam^2*(taperRaw (x-t)-1))
  have hD := κ_times_int rawD_int.locallyIntegrable x
  have hDD := κ_times_int rawDD_int.locallyIntegrable x
  have hR := taper_remainder_int x
  have he : (fun t=>κ t*(rawDD (x-t)-2*lam*rawD (x-t)+lam^2*(taperRaw (x-t)-1)))=
    fun t=>κ t*rawDD (x-t)-(2*lam)*(κ t*rawD (x-t))+lam^2*(κ t*(taperRaw (x-t)-1)) := by funext t;ring
  have hs : (∫ t,κ t*rawDD (x-t)-2*lam*(κ t*rawD (x-t)))=
    (∫ t,κ t*rawDD (x-t))-(∫ t,2*lam*(κ t*rawD (x-t))) := integral_sub hDD (hD.const_mul _)
  have ha : (∫ t,κ t*rawDD (x-t)-2*lam*(κ t*rawD (x-t))+lam^2*(κ t*(taperRaw (x-t)-1)))=
    (∫ t,κ t*rawDD (x-t)-2*lam*(κ t*rawD (x-t)))+(∫ t,lam^2*(κ t*(taperRaw (x-t)-1))) :=
    integral_add (hDD.sub (hD.const_mul _)) (hR.const_mul _)
  rw [he,ha,hs,integral_const_mul,integral_const_mul]
  rw [show (∫ t,κ t*(taperRaw (x-t)-1))=taper x-1 from taper_remainder x]

theorem component_mix3 (lam x : ℝ) : component3 lam x=mix lam (rawComp lam 3) x := by
  rw [show rawComp lam 3=fun t=>Real.exp (-lam*t)*(rawDDD t-3*lam*rawDD t+3*lam^2*rawD t-lam^3*(taperRaw t-1)) from rfl,base_mix]
  unfold component3
  rw [taper_ddd,taper_dd,taper_d]
  congr 1
  change (∫ t,κ t*rawDDD (x-t))-3*lam*(∫ t,κ t*rawDD (x-t))+3*lam^2*(∫ t,κ t*rawD (x-t))-lam^3*(taper x-1)=
    ∫ t,κ t*(rawDDD (x-t)-3*lam*rawDD (x-t)+3*lam^2*rawD (x-t)-lam^3*(taperRaw (x-t)-1))
  have hD := κ_times_int rawD_int.locallyIntegrable x
  have hDD := κ_times_int rawDD_int.locallyIntegrable x
  have hDDD := κ_times_int rawDDD_int.locallyIntegrable x
  have hR := taper_remainder_int x
  have he : (fun t=>κ t*(rawDDD (x-t)-3*lam*rawDD (x-t)+3*lam^2*rawD (x-t)-lam^3*(taperRaw (x-t)-1)))=
    fun t=>κ t*rawDDD (x-t)-(3*lam)*(κ t*rawDD (x-t))+(3*lam^2)*(κ t*rawD (x-t))-lam^3*(κ t*(taperRaw (x-t)-1)) := by funext t;ring
  have hs : (∫ t,κ t*rawDDD (x-t)-3*lam*(κ t*rawDD (x-t)))=
    (∫ t,κ t*rawDDD (x-t))-(∫ t,3*lam*(κ t*rawDD (x-t))) := integral_sub hDDD (hDD.const_mul _)
  have ha : (∫ t,κ t*rawDDD (x-t)-3*lam*(κ t*rawDD (x-t))+3*lam^2*(κ t*rawD (x-t)))=
    (∫ t,κ t*rawDDD (x-t)-3*lam*(κ t*rawDD (x-t)))+(∫ t,3*lam^2*(κ t*rawD (x-t))) :=
    integral_add (hDDD.sub (hDD.const_mul _)) (hD.const_mul _)
  have ht : (∫ t,κ t*rawDDD (x-t)-3*lam*(κ t*rawDD (x-t))+3*lam^2*(κ t*rawD (x-t))-lam^3*(κ t*(taperRaw (x-t)-1)))=
    (∫ t,κ t*rawDDD (x-t)-3*lam*(κ t*rawDD (x-t))+3*lam^2*(κ t*rawD (x-t)))-(∫ t,lam^3*(κ t*(taperRaw (x-t)-1))) :=
    integral_sub ((hDDD.sub (hDD.const_mul _)).add (hD.const_mul _)) (hR.const_mul _)
  rw [he,ht,ha,hs,integral_const_mul,integral_const_mul,integral_const_mul]
  rw [show (∫ t,κ t*(taperRaw (x-t)-1))=taper x-1 from taper_remainder x]

def compD (lam : ℝ) (j : ℕ) : ℝ→ℝ :=
  match j with | 0=>component lam | 1=>component1 lam | 2=>component2 lam | 3=>component3 lam | _=>fun _=>0

theorem compD_mix (lam : ℝ) {j : ℕ} (hj : j≤3) : compD lam j=mix lam (rawComp lam j) := by
  interval_cases j
  · exact funext (component_mix0 lam)
  · exact funext (component_mix1 lam)
  · exact funext (component_mix2 lam)
  · exact funext (component_mix3 lam)

theorem compD_energy {lam : ℝ} (hl : 0≤lam) {j : ℕ} (hj : j≤3)
    (hf : Integrable (rawComp lam j)) (hf2 : Integrable (fun x=>(rawComp lam j x)^2)) :
    Integrable (fun x=>(compD lam j x)^2) ∧
      (∫ x,(compD lam j x)^2)≤Real.exp (2*lam*Resolution.Base224.ε)*(∫ x,(rawComp lam j x)^2) := by
  rw [compD_mix lam hj]
  exact mix_energy hf hf2 hl

#print axioms compD_energy
end EHReflect.Arithmetic.Hybrid91
