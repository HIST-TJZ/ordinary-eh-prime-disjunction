import EHReflect.FractionBeta
import EHReflect.FractionTerms

/-! Expectation on a compact interval, with explicit mass and density bounds. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

def Z : ℝ := ∫ r in (0:ℝ)..1, wt r
def pdf (r : ℝ) := wt r/Z
def mean (f : ℝ → ℝ) := ∫ r in (0:ℝ)..1, pdf r * f r

theorem denomLe {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : denom r ≤ 1 := by
  have h₁ : r^4 ≤ r := pow_le_of_le_one hr.1 hr.2 (by decide)
  have h₂ : (1-r)^4 ≤ 1-r := pow_le_of_le_one (sub_nonneg.mpr hr.2)
    (sub_le_self _ hr.1) (by decide)
  unfold denom
  linarith only [h₁,h₂]

theorem denomGe (r : ℝ) : 1/8 ≤ denom r := by
  have h : denom r = 1/8+3*(r-1/2)^2+2*((r-1/2)^2)^2 := by unfold denom;ring
  rw [h]
  linarith only [sq_nonneg (r-1/2),sq_nonneg ((r-1/2)^2)]

theorem mass : 1/3 ≤ Z := by
  have hu : (∫ r in (0:ℝ)..1, 2*term 2 (1-r)) = 1/3 := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left,
      sub_self,sub_zero,termInt]
    norm_num [term,Nat.factorial]
  rw [← hu,Z]
  have hc : Continuous (fun r : ℝ => 2*term 2 (1-r)) :=
    continuous_const.mul ((termCont 2).comp (continuous_const.sub continuous_id'))
  apply intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
    (wtCont.intervalIntegrable _ _)
  intro r hr
  rw [wt,le_div_iff₀ (denomPos r)]
  have hh := mul_le_of_le_one_right (sq_nonneg (1-r)) (denomLe hr)
  norm_num [term,Nat.factorial]
  linarith only [hh]

theorem Zpos : 0 < Z := lt_of_lt_of_le (by norm_num) mass
theorem pdfCont : Continuous pdf := wtCont.div_const _
theorem pdfNN (r : ℝ) : 0 ≤ pdf r := div_nonneg (weights r) Zpos.le

theorem pdfBound {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : pdf r ≤ 24 := by
  have hh : (1-r)^2 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hr.2) (sub_le_self _ hr.1)
  have hw : wt r ≤ 8 := (div_le_iff₀ (denomPos r)).mpr (by linarith only [hh,denomGe r])
  exact (div_le_iff₀ Zpos).mpr (by linarith only [mass,hw])

theorem norm_pdf : (∫ r in (0:ℝ)..1, pdf r) = 1 := by
  unfold pdf
  rw [intervalIntegral.integral_div]
  exact div_self Zpos.ne'

theorem mean_const (a : ℝ) : mean (fun _ => a) = a := by
  rw [mean,intervalIntegral.integral_mul_const,norm_pdf,one_mul]

theorem mean_mul (c : ℝ) (f : ℝ → ℝ) : mean (fun r => c*f r) = c*mean f := by
  unfold mean
  simp_rw [mul_left_comm (pdf _) c]
  rw [intervalIntegral.integral_const_mul]

variable {f g : ℝ → ℝ}

theorem mean_add (hf : Continuous f) (hg : Continuous g) :
    mean (fun r => f r+g r) = mean f + mean g := by
  unfold mean
  simp_rw [mul_add]
  exact intervalIntegral.integral_add ((pdfCont.mul hf).intervalIntegrable _ _)
    ((pdfCont.mul hg).intervalIntegrable _ _)

theorem mean_sub (hf : Continuous f) (hg : Continuous g) :
    mean (fun r => f r-g r) = mean f - mean g := by
  unfold mean
  simp_rw [mul_sub]
  exact intervalIntegral.integral_sub ((pdfCont.mul hf).intervalIntegrable _ _)
    ((pdfCont.mul hg).intervalIntegrable _ _)

theorem mean_sum {ι : Type*} {t : Finset ι} {F : ι → ℝ → ℝ}
    (hf : ∀ i ∈ t, Continuous (F i)) :
    mean (fun x => ∑ i ∈ t, F i x) = ∑ i ∈ t, mean (F i) := by
  unfold mean
  simp_rw [mul_sum]
  exact intervalIntegral.integral_finset_sum (f:=fun i r => pdf r * F i r)
    (fun i hi => (pdfCont.mul (hf i hi)).intervalIntegrable _ _)

theorem mean_param {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    [LocallyCompactSpace α] {F : α → ℝ → ℝ} (hf : Continuous (Function.uncurry F)) :
    Continuous (fun x => mean (F x)) := by
  unfold mean
  simp_rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous
    (f:=fun x r => pdf r * F x r) ((pdfCont.comp continuous_snd).mul hf) isCompact_Icc

#print axioms denomLe
#print axioms denomGe
#print axioms mass
#print axioms pdfBound
#print axioms norm_pdf
#print axioms mean_add
#print axioms mean_sum
#print axioms mean_param
end EHReflect.Fractional
