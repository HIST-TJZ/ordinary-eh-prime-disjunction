import EHReflect.HybridH91
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
noncomputable section
namespace EHReflect.Arithmetic.Hybrid91
open Set MeasureTheory Filter Topology Short
open scoped ContDiff Interval

def G1 (x : ℝ) := 40*(Real.exp (-40*x)-Real.exp (-20*x))
def G2 (x : ℝ) := 800*Real.exp (-20*x)-1600*Real.exp (-40*x)

theorem G_d_eq : deriv expG=G1 := funext fun x=>(G_deriv x).deriv
theorem G_dd_eq : deriv (deriv expG)=G2 := by
  rw [G_d_eq]
  funext x
  have hh := (((exp_deriv 40 x).sub (exp_deriv 20 x)).const_mul 40).deriv
  convert hh using 1 <;> simp [G1,G2] <;> ring

theorem G1_sq (x : ℝ) : G1 x^2=1600*(Real.exp (-80*x)-2*Real.exp (-60*x)+Real.exp (-40*x)) := by
  unfold G1
  rw [show Real.exp (-80*x)=Real.exp (-40*x)^2 by rw [sq,← Real.exp_add];congr 1;ring,
    show Real.exp (-60*x)=Real.exp (-40*x)*Real.exp (-20*x) by rw [← Real.exp_add];congr 1;ring,
    show Real.exp (-40*x)=Real.exp (-20*x)^2 by rw [sq,← Real.exp_add];congr 1;ring]
  ring

theorem G2_sq (x : ℝ) : G2 x^2=640000*Real.exp (-40*x)-2560000*Real.exp (-60*x)+2560000*Real.exp (-80*x) := by
  unfold G2
  rw [show Real.exp (-80*x)=Real.exp (-40*x)^2 by rw [sq,← Real.exp_add];congr 1;ring,
    show Real.exp (-60*x)=Real.exp (-40*x)*Real.exp (-20*x) by rw [← Real.exp_add];congr 1;ring,
    show Real.exp (-40*x)=Real.exp (-20*x)^2 by rw [sq,← Real.exp_add];congr 1;ring]
  ring

theorem exp_tail {a : ℝ} (ha : a<0) :
    IntegrableOn (fun x=>Real.exp (a*x)) (Ioi (0:ℝ)) ∧
      (∫ x in Ioi (0:ℝ),Real.exp (a*x))= -1/a := by
  refine ⟨integrableOn_exp_mul_Ioi ha _,?_⟩
  rw [integral_exp_mul_Ioi ha]
  norm_num

theorem G1_energy : IntegrableOn (fun x=>G1 x^2) (Ioi (0:ℝ)) ∧
    (∫ x in Ioi (0:ℝ),G1 x^2)=20/3 := by
  obtain ⟨h4,e4⟩ := exp_tail (show (-40:ℝ)<0 by norm_num)
  obtain ⟨h6,e6⟩ := exp_tail (show (-60:ℝ)<0 by norm_num)
  obtain ⟨h8,e8⟩ := exp_tail (show (-80:ℝ)<0 by norm_num)
  simp_rw [G1_sq]
  have hh : Integrable (fun x=>Real.exp (-80*x)-2*Real.exp (-60*x)) (volume.restrict (Ioi 0)) :=
    h8.sub (h6.const_mul _)
  refine ⟨(hh.add h4).const_mul _,?_⟩
  rw [integral_const_mul,integral_add hh h4,integral_sub h8 (h6.const_mul _),integral_const_mul,e4,e6,e8]
  norm_num

theorem G2_energy : IntegrableOn (fun x=>G2 x^2) (Ioi (0:ℝ)) ∧
    (∫ x in Ioi (0:ℝ),G2 x^2)=16000/3 := by
  obtain ⟨h4,e4⟩ := exp_tail (show (-40:ℝ)<0 by norm_num)
  obtain ⟨h6,e6⟩ := exp_tail (show (-60:ℝ)<0 by norm_num)
  obtain ⟨h8,e8⟩ := exp_tail (show (-80:ℝ)<0 by norm_num)
  simp_rw [G2_sq]
  have hh : Integrable (fun x=>640000*Real.exp (-40*x)-2560000*Real.exp (-60*x)) (volume.restrict (Ioi 0)) :=
    (h4.const_mul _).sub (h6.const_mul _)
  refine ⟨hh.add (h8.const_mul _),?_⟩
  rw [integral_add hh (h8.const_mul _),integral_sub (h4.const_mul _) (h6.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul,e4,e6,e8]
  norm_num

theorem G1_energy_bound : (∫ x in (0:ℝ)..1,G1 x^2)≤20/3 := by
  rw [← G1_energy.2,intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_mono_set G1_energy.1 (Eventually.of_forall fun _=>sq_nonneg _) (Eventually.of_forall fun x hx=>hx.1)

theorem G2_energy_bound : (∫ x in (0:ℝ)..1,G2 x^2)≤16000/3 := by
  rw [← G2_energy.2,intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_mono_set G2_energy.1 (Eventually.of_forall fun _=>sq_nonneg _) (Eventually.of_forall fun x hx=>hx.1)

theorem profile_d_eq {x : ℝ} (hx : 0<x) : deriv profile x=G1 x+Hj 1 x := by
  have he : profile =ᶠ[𝓝 x] (fun y=>expG y+Hpos y) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact profile_split hy.le
  rw [he.deriv_eq]
  exact ((G_deriv x).add (Hj_deriv (by decide : (0:ℕ)<3) x)).deriv

theorem profile_dd_eq {x : ℝ} (hx : 0<x) : deriv (deriv profile) x=G2 x+Hj 2 x := by
  have he : profile =ᶠ[𝓝 x] (fun y=>expG y+Hpos y) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact profile_split hy.le
  have hE := he.deriv.deriv_eq
  have hh : deriv (fun y=>expG y+Hpos y)=fun y=>G1 y+Hj 1 y := funext fun y=>((G_deriv y).add (Hj_deriv (by decide : (0:ℕ)<3) y)).deriv
  rw [hE,hh]
  have hG := ((contDiff_infty_iff_deriv.mp G_smooth).2.differentiable (by simp) x).hasDerivAt
  have hhG : deriv G1=G2 := by rw [← G_d_eq,G_dd_eq]
  rw [G_d_eq,hhG] at hG
  exact (hG.add (Hj_deriv (by decide : (1:ℕ)<3) x)).deriv

#print axioms G1_energy_bound
#print axioms G2_energy_bound
end EHReflect.Arithmetic.Hybrid91
