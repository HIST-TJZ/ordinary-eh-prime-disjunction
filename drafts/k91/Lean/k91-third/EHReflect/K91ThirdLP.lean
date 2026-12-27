import EHReflect.K91ThirdBlock00
import EHReflect.K91ThirdBlock01
import EHReflect.K91ThirdBlock02
import EHReflect.K91ThirdBlock03
import EHReflect.K91ThirdBlock04
import EHReflect.K91ThirdBlock05
import EHReflect.K91ThirdBlock06
import EHReflect.K91ThirdBlock07
import EHReflect.K91ThirdBlock08
import EHReflect.K91ThirdBlock09
import EHReflect.K91ThirdBlock10
import EHReflect.K91ThirdBlock11
import EHReflect.K91ThirdBlock12
import EHReflect.K91ThirdBlock13
import EHReflect.K91ThirdBlock14
import EHReflect.K91ThirdBlock15
import EHReflect.K91ThirdBlock16
import EHReflect.K91ThirdBlock17
import EHReflect.K91ThirdBlock18
import EHReflect.K91ThirdBlock19
import EHReflect.K91ThirdBlock20
import EHReflect.K91ThirdBlock21
import EHReflect.K91ThirdBlock22
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_grade9_lower : -thirdF91 f [2,2,2]≤(1547/3:ℝ)*δ := by
  have b0 := third_block_00 hf hs hδ hS hD
  have b1 := third_block_01 hf hs hδ hS hD
  have b2 := third_block_02 hf hs hδ hS hD
  have b3 := third_block_03 hf hs hδ hS hD
  have b4 := third_block_04 hf hs hδ hS hD
  have b5 := third_block_05 hf hs hδ hS hD
  have b6 := third_block_06 hf hs hδ hS hD
  have b7 := third_block_07 hf hs hδ hS hD
  have b8 := third_block_08 hf hs hδ hS hD
  have b9 := third_block_09 hf hs hδ hS hD
  have b10 := third_block_10 hf hs hδ hS hD
  have b11 := third_block_11 hf hs hδ hS hD
  have b12 := third_block_12 hf hs hδ hS hD
  have b13 := third_block_13 hf hs hδ hS hD
  have b14 := third_block_14 hf hs hδ hS hD
  have b15 := third_block_15 hf hs hδ hS hD
  have b16 := third_block_16 hf hs hδ hS hD
  have b17 := third_block_17 hf hs hδ hS hD
  have b18 := third_block_18 hf hs hδ hS hD
  have b19 := third_block_19 hf hs hδ hS hD
  have b20 := third_block_20 hf hs hδ hS hD
  have b21 := third_block_21 hf hs hδ hS hD
  have b22 := third_block_22 hf hs hδ hS hD
  linear_combination b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12 + b13 + b14 + b15 + b16 + b17 + b18 + b19 + b20 + b21 + b22
#print axioms third_grade9_lower
end
end EHReflect.Moments
