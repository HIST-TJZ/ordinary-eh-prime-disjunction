import EHReflect.CubeBasic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
noncomputable section
namespace EHReflect.MaskFourier91
open MeasureTheory Filter Set
set_option maxHeartbeats 300000

def Iatom (b lam : ℝ) (j : ℕ) (x : ℝ) := if b<x then Real.exp (-(j*lam/b)*x)/x else 0

theorem Iatom_nn {b : ℝ} (hb : 0<b) (lam : ℝ) (j : ℕ) (x : ℝ) : 0≤Iatom b lam j x := by
  unfold Iatom
  split
  · next hx=>exact div_nonneg (Real.exp_nonneg _) (hb.trans hx).le
  · exact le_rfl

theorem Iatom_meas (b lam : ℝ) (j : ℕ) : Measurable (Iatom b lam j) := by
  unfold Iatom
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable).div measurable_id) measurable_const

theorem Iatom_sup {b lam : ℝ} (hb : 0<b) (hlam : 0<lam) {j : ℕ} (hj : 0<j) (x : ℝ) :
    Iatom b lam j x≤Real.exp (-(j*lam))/b := by
  unfold Iatom
  split
  · next hx =>
    have hrate : 0<(j:ℝ)*lam/b := by positivity
    have hx' : 0<x := hb.trans hx
    have hE : Real.exp (-(j*lam/b)*x)≤Real.exp (-(j*lam)) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hx.le hrate.le
      have hB : (j*lam/b)*b=(j:ℝ)*lam := by field_simp
      rw [hB] at h
      linarith
    exact (div_le_div_of_nonneg_right hE hx'.le).trans (div_le_div_of_nonneg_left (Real.exp_nonneg _) hb hx.le)
  · positivity

theorem Iatom_dom {b lam : ℝ} (hb : 0<b) (j : ℕ) (x : ℝ) :
    Iatom b lam j x≤(Ioi b).indicator (fun x=>Real.exp (-(j*lam/b)*x)/b) x := by
  unfold Iatom
  by_cases hx : b<x
  · rw [if_pos hx,indicator_of_mem (show x∈Ioi b from hx)]
    exact div_le_div_of_nonneg_left (Real.exp_nonneg _) hb hx.le
  · rw [if_neg hx,indicator_of_not_mem (show x∉Ioi b from hx)]

theorem Iatom_integrable {b lam : ℝ} (hb : 0<b) (hlam : 0<lam) {j : ℕ} (hj : 0<j) : Integrable (Iatom b lam j) := by
  have hrate : -(j*lam/b:ℝ)<0 := neg_lt_zero.mpr (by positivity)
  have hi : IntegrableOn (fun x=>Real.exp (-(j*lam/b)*x)/b) (Ioi b) :=
    (integrableOn_exp_mul_Ioi hrate b).div_const b
  apply ((integrable_indicator_iff measurableSet_Ioi).mpr hi).mono' (Iatom_meas b lam j).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (Iatom_nn hb lam j x)]
  exact Iatom_dom hb j x

theorem Iatom_mass {b lam : ℝ} (hb : 0<b) (hlam : 0<lam) {j : ℕ} (hj : 0<j) :
    (∫ x,Iatom b lam j x)≤Real.exp (-(j*lam))/(j*lam) := by
  have hrate : -(j*lam/b:ℝ)<0 := neg_lt_zero.mpr (by positivity)
  have hi : IntegrableOn (fun x=>Real.exp (-(j*lam/b)*x)/b) (Ioi b) :=
    (integrableOn_exp_mul_Ioi hrate b).div_const b
  refine (integral_mono (Iatom_integrable hb hlam hj) ((integrable_indicator_iff measurableSet_Ioi).mpr hi)
    (Iatom_dom hb j)).trans_eq ?_
  rw [integral_indicator measurableSet_Ioi,integral_div,integral_exp_mul_Ioi hrate]
  have he : -(j*lam/b)*b=-(j*lam:ℝ) := by field_simp <;> ring
  rw [he]
  field_simp [show (j:ℝ)≠0 by positivity,hlam.ne',hb.ne']
  ring

#print axioms Iatom_sup
#print axioms Iatom_integrable
#print axioms Iatom_mass
end EHReflect.MaskFourier91
