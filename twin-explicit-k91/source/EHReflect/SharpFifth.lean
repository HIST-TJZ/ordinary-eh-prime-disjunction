import EHReflect.FifthPrice
import EHReflect.SharpOpen
import EHReflect.SharpGain

/-! Numerical fifth-moment payment using the true slope and rank costs. -/
noncomputable section
namespace EHReflect.Resolution.Sharp
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Tower Tilt Four Fifth

def concrete : Fifth.Cost (200*Sharp.allowance) 378 (2^31) := by
  refine ⟨25733024,4663733760000,3442500,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,?_,?_⟩
  · rw [Fifth.firstK,Sharp.allowance]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (expHigh (by norm_num : (2:ℝ)*(81/128) ≤ 2))
        (by positivity)) (by positivity)).trans (by norm_num)
  · norm_num [Four.secondK,Sharp.allowance]
  · rw [Fifth.massK,Sharp.allowance]
    exact (mul_le_mul_of_nonneg_left (expHigh (by norm_num : (162:ℝ)/128 ≤ 2))
      (by positivity)).trans (by norm_num)
  · norm_num

#print axioms concrete
end EHReflect.Resolution.Sharp
