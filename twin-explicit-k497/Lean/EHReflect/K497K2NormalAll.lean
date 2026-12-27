import EHReflect.K497K2Normal0
import EHReflect.K497K2Normal1
import EHReflect.K497K2Normal2
import EHReflect.K497K2Normal3
import EHReflect.K497K2Normal4
import EHReflect.K497K2Normal5
import EHReflect.K497K2Normal6
import EHReflect.K497K2Normal7
import EHReflect.K497K2Normal8
import EHReflect.K497K2Normal9
noncomputable section
namespace EHReflect.Resolution.K497
open Set ABudget
set_option maxHeartbeats 1000000
theorem normalizedAll (i : ℕ) (hi : i < 200) :
    ((k2Plo i:ℝ)/(k2S:ℝ)≤normalizedSlope (zMid i:ℝ) ∧
     normalizedSlope (zMid i:ℝ)≤(k2Phi i:ℝ)/(k2S:ℝ)) ∧
    (∀ x : ℝ, (i:ℝ)/200 ≤ x → x ≤ ((i:ℝ)+1)/200 → |turnPoly x| ≤ (k2Tcur i:ℝ)/10) := by
  by_cases h0 : i < 20
  · exact normalized_0 i (by omega) h0
  by_cases h1 : i < 40
  · exact normalized_1 i (by omega) h1
  by_cases h2 : i < 60
  · exact normalized_2 i (by omega) h2
  by_cases h3 : i < 80
  · exact normalized_3 i (by omega) h3
  by_cases h4 : i < 100
  · exact normalized_4 i (by omega) h4
  by_cases h5 : i < 120
  · exact normalized_5 i (by omega) h5
  by_cases h6 : i < 140
  · exact normalized_6 i (by omega) h6
  by_cases h7 : i < 160
  · exact normalized_7 i (by omega) h7
  by_cases h8 : i < 180
  · exact normalized_8 i (by omega) h8
  exact normalized_9 i (by omega) hi
#print axioms normalizedAll
end EHReflect.Resolution.K497
