import EHReflect.DirectMarkRate224
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Limit Filter Topology
open scoped ContDiff
open DirectMark224

def localRho91 : ℝ := 3/3250
def localW091 : ℝ := 5563/13000
def localWK91 : ℝ := 477207/2000000
def cutK091 : ℝ := 6931/10^6

theorem rateK0_bound91 :
    (101/100)/localWK91 * rate cutK091 (712612/10^8) (614994/10^5) (74/10000) (382/10)
      ≤87739/10000 := by
  have h : Real.sqrt cutK091≤83252628/10^9 := Real.sqrt_le_iff.mpr (by norm_num [cutK091])
  unfold rate
  norm_num [cutK091,localWK91] at h ⊢
  linarith only [h]

theorem rateSmallB_bound91 :
    (101/100)/localW091*((142000/(2*(374959/1000))+(101/100)*(374959/1000)/2)*(2*Real.sqrt localRho91))
      ≤543139/10000 := by
  have h : Real.sqrt localRho91≤3038218102/10^11 := Real.sqrt_le_iff.mpr (by norm_num [localRho91])
  norm_num [localRho91,localW091] at h ⊢
  linarith only [h]

#print axioms rateK0_bound91
#print axioms rateSmallB_bound91
end EHReflect.Arithmetic.Frozen91
