import EHReflect.HybridFourierCaps91
import EHReflect.MaskFourierEnergy91
import Mathlib.Analysis.Complex.RealDeriv
noncomputable section
namespace EHReflect.Arithmetic.Hybrid91
open MeasureTheory Filter Set Complex
open scoped ContDiff FourierTransform ComplexConjugate Topology
set_option maxHeartbeats 1000000

def tailD (j : ℕ) (x : ℝ) := -2*(-20:ℝ)^j*Real.exp (-20*x)+(-40:ℝ)^j*Real.exp (-40*x)
theorem tailD_deriv (j : ℕ) (x : ℝ) : HasDerivAt (tailD j) (tailD (j+1) x) x := by
  have h (c : ℝ) := (Real.hasDerivAt_exp (c*x)).comp x ((hasDerivAt_id x).const_mul c)
  convert (((h (-20)).const_mul (-2*(-20:ℝ)^j)).add ((h (-40)).const_mul ((-40:ℝ)^j))) using 1
  simp [tailD,pow_succ];ring

theorem Hpos_iter_tail (j : ℕ) {x : ℝ} (hx : 1<x) :
    iteratedDeriv j Hpos x=tailD j x := by
  induction j generalizing x with
  | zero =>
    rw [iteratedDeriv_zero,Hpos_eq,taper_zero (by norm_num [right,Resolution.Base224.ε];linarith)]
    simp [tailD,expG]
    ring
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have h : iteratedDeriv j Hpos =ᶠ[𝓝 x] tailD j := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ih hy
    rw [h.deriv_eq,(tailD_deriv j x).deriv]

theorem Hpos_iter_zero (j : ℕ) {x : ℝ} (hx : x<0) : iteratedDeriv j Hpos x=0 := by
  induction j generalizing x with
  | zero =>
    rw [iteratedDeriv_zero,Hpos_eq,taper_one (by norm_num [left,Resolution.Base224.ε];linarith),sub_self,zero_mul]
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have h : iteratedDeriv j Hpos =ᶠ[𝓝 x] (fun _=>0) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact ih hy
    rw [h.deriv_eq,deriv_const]

theorem Hpos_iter_integrable (j : ℕ) : Integrable (iteratedDeriv j Hpos) := by
  have hz : IntegrableOn (fun _ : ℝ=>(0:ℝ)) (Iio 0) := integrable_zero ℝ ℝ (volume.restrict (Iio 0))
  have h0 : IntegrableOn (iteratedDeriv j Hpos) (Iio 0) :=
    hz.congr_fun (fun x hx=>(Hpos_iter_zero j hx).symm) measurableSet_Iio
  have hc : Continuous (iteratedDeriv j Hpos) :=
    ContDiff.continuous_iteratedDeriv j Hpos_smooth (WithTop.coe_le_coe.mpr (le_of_lt (ENat.coe_lt_top j)))
  have h1 : IntegrableOn (iteratedDeriv j Hpos) (Icc 0 1) := hc.continuousOn.integrableOn_Icc
  have ht : IntegrableOn (tailD j) (Ioi 1) :=
    (((integrableOn_exp_mul_Ioi (by norm_num : (-20:ℝ)<0) 1).const_mul (-2*(-20:ℝ)^j)).add
      ((integrableOn_exp_mul_Ioi (by norm_num : (-40:ℝ)<0) 1).const_mul ((-40:ℝ)^j)))
  have h2 : IntegrableOn (iteratedDeriv j Hpos) (Ioi 1) :=
    ht.congr_fun (fun x hx=>(Hpos_iter_tail j hx).symm) measurableSet_Ioi
  have h := (h0.union h1).union h2
  have he : Iio (0:ℝ)∪Icc 0 1∪Ioi 1=univ := by
    ext x
    simp only [mem_union,mem_Iio,mem_Icc,mem_Ioi,mem_univ,iff_true]
    by_cases hx : x<0
    · exact Or.inl (Or.inl hx)
    by_cases hx' : x≤1
    · exact Or.inl (Or.inr ⟨le_of_not_gt hx,hx'⟩)
    · exact Or.inr (lt_of_not_ge hx')
  rwa [he,integrableOn_univ] at h

theorem Heven_iter (j : ℕ) (x : ℝ) :
    iteratedDeriv j Heven x=iteratedDeriv j Hpos x+(-1:ℝ)^j*iteratedDeriv j Hpos (-x) := by
  change iteratedDeriv j (Hpos + Hpos ∘ (fun x=>-id x)) x=_
  rw [iteratedDeriv_add (Hpos_smooth.of_le (WithTop.coe_le_coe.mpr (le_of_lt (ENat.coe_lt_top j)))).contDiffAt
      ((Hpos_smooth.comp contDiff_id.neg).of_le (WithTop.coe_le_coe.mpr (le_of_lt (ENat.coe_lt_top j)))).contDiffAt]
  change iteratedDeriv j Hpos x+iteratedDeriv j (fun x=>Hpos (-x)) x=_
  rw [iteratedDeriv_comp_neg]
  rfl

theorem Heven_iter_integrable (j : ℕ) : Integrable (iteratedDeriv j Heven) := by
  change Integrable (fun x=>iteratedDeriv j Heven x)
  simp_rw [Heven_iter]
  exact (Hpos_iter_integrable j).add ((Hpos_iter_integrable j).comp_neg.const_mul _)

def Hcomplex (x : ℝ) : ℂ := (Heven x:ℂ)
theorem Hcomplex_smooth : ContDiff ℝ ∞ Hcomplex := Complex.ofRealCLM.contDiff.comp Heven_smooth
theorem Hcomplex_iter (j : ℕ) (x : ℝ) : iteratedDeriv j Hcomplex x=((iteratedDeriv j Heven x:ℝ):ℂ) := by
  induction j generalizing x with
  | zero => simp [Hcomplex]
  | succ j ih =>
    rw [iteratedDeriv_succ,show iteratedDeriv j Hcomplex=(fun x=>((iteratedDeriv j Heven x:ℝ):ℂ)) from funext ih,iteratedDeriv_succ]
    have hd := ContDiff.differentiable_iteratedDeriv j Heven_smooth (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top j))
    exact ((hd x).hasDerivAt.ofReal_comp).deriv

theorem Hcomplex_iter_integrable (j : ℕ) : Integrable (iteratedDeriv j Hcomplex) := by
  change Integrable (fun x=>iteratedDeriv j Hcomplex x)
  simp_rw [Hcomplex_iter]
  exact Complex.ofRealCLM.integrable_comp (Heven_iter_integrable j)

theorem Hcomplex_energy :
    (∫ t,(1+(2*Real.pi*t)^2)^3*‖𝓕 Hcomplex t‖^2)≤SBound := by
  rw [MaskFourier91.weighted_energy Hcomplex_smooth (fun j _=>Hcomplex_iter_integrable j)]
  simp_rw [Hcomplex,Hcomplex_iter,Complex.norm_real,Real.norm_eq_abs,sq_abs,iteratedDeriv_succ,iteratedDeriv_zero]
  exact energy_S
#print axioms Hcomplex_iter_integrable
#print axioms Hcomplex_energy
end EHReflect.Arithmetic.Hybrid91
