import EHReflect.ABudgetRate15Evidence
import EHReflect.ABudgetPhysicalNet
import EHReflect.ABudgetRatesProduct
import EHReflect.ABudgetNatInterface
noncomputable section
open EHReflect.Resolution.ABudgetHeteroShort (fourth reserve real_ranks)
open EHReflect.Resolution.ABudgetPhysicalNet (oddPriceNet movingExact)
open EHReflect.Resolution.ABudgetFinePhysical (markCharge)
namespace EHReflect.Resolution.ABudgetPhysical885
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff
open ShortShift (thirdExactConstant thirdExactBound)
open ABudgetRate15 (prices)
open Weighted Separate Leibniz
open ABudget (exactOddCost oddCharge oddCharge_up rationalPeak99)
def fineIndex : ℕ := 14300^64
theorem fine_index_ge : 64≤fineIndex := by decide
theorem rad_fine : rad fineIndex=width 14300 := by norm_num [fineIndex,Path.rad,Path.width]
theorem fine_depth : 1≤2^884*width 14300 := by norm_num [Path.width,Path.rad]

theorem rate : Up 2 prices.A 15 := by constructor <;> norm_num [ABudgetRate15.prices,ABudgetRate15.amount]
theorem odd40 : Up 2 (exactOddCost prices.A) 40 := by
  constructor <;> norm_num [exactOddCost,ABudget.forwardBudget,ABudgetRate15.prices,ABudgetRate15.amount]
theorem width9 : Down 2 (width 9) (-203) := by
  constructor <;> norm_num [Path.width,Path.rad,zpow_neg]
theorem band16 : Down 2 (band 16) (-200) := by
  constructor <;> norm_num [Path.band,Path.rad,zpow_neg]
theorem switch16 : Down 2 (switchWindow (band 16)) (-201) := by
  have hp := band_pos (by decide : 2 ≤ 16)
  have hs := (switchWindow_bounds hp (band_limit (by decide : 2 ≤ 16))).2.1
  have hi := band16.div (upBase le_rfl) (by norm_num)
  exact ⟨le_rfl,hi.lo.trans (by linarith only [hp,hs])⟩
theorem thirdNat (m B : ℕ) (hm : 2 ≤ m) (hB : Down 2 (width m) (-(B:ℤ))) :
    Up 2 (prices.thirdCost m) (156+(B:ℤ)) := by
  let f := width m
  have hf := width_pos hm
  have hf1 : f ≤ 1 := width_one hm
  have hnon : 0 ≤ prices.thirdCost m := by
    change 0 ≤ 3*(sqConst (quotCap 5)/f)*(shieldCost/(1/64)*4)+1
    unfold shieldCost sqConst
    positivity
  have ht : prices.thirdCost m ≤ (thirdExactConstant+1)/f := by
    change 3*(sqConst (quotCap 5)/f)*(shieldCost/(1/64)*4)+1 ≤ _
    rw [le_div_iff₀ hf]
    have he : (3*(sqConst (quotCap 5)/f)*(shieldCost/(1/64)*4)+1)*f = thirdExactConstant+f := by
      unfold thirdExactConstant
      field_simp [hf.ne']
    rw [he]
    linarith
  exact ⟨le_rfl,hnon,ht.trans (((thirdExactBound.div hB).raise (by omega)).hi)⟩
theorem faceNat (m B t : ℕ) (ht : t ≤ 16777216) (hB : Down 2 (width m) (-(B:ℤ))) :
    Up 2 (Support.faceCost (prices.A/width m) (Four.dy t)) (67+(B:ℤ)-t) := by
  have hB' := rate.div hB
  have h₁ := up2 3 2 (by norm_num) (by norm_num)
  have h₂ := upBase (le_refl (2:ℝ))
  have h₃ := (hB'.mul (h₂.mul (upDy t))).mul (h₁.mul ((logarithm ht).pow 2))
  exact ((hB'.mul (h₁.mul (upDy t))).add h₃).raise (by
    norm_num only [Nat.cast_ofNat];omega)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem payment9 : oddPriceNet prices 9 14300 884 (Four.dy 550) (Four.dy 550) (2^593) ≤
    Four.dy 36 * switchWindow (band 16) := by
  have h₀ := faceNat 9 203 550 (by decide) width9
  have h₁ := ((up2 6 3 (by norm_num) (by norm_num)).mul
    (((upDy 550).div width9).pow 2)).mul (thirdNat 9 203 (by decide) width9)
  have hs := add_le_add (h₀.le (downDy 245) (by decide)) (h₁.le (downDy 245) (by decide))
  have hwin := (switchWindow_bounds (band_pos (by decide : 2 ≤ 16)) (band_limit (by decide : 2 ≤ 16))).2.1
  unfold oddPriceNet
  rw [← add_assoc]
  refine (add_le_add_right hs _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left hwin (Four.dy_pos 36).le)
  norm_num [ABudgetRate15.prices,ABudgetRate15.amount,exactOddCost,ABudget.forwardBudget,
    markCharge,ABudgetHeteroShort.fourth,ABudgetHeteroShort.reserve,ABudgetHeteroShort.scope,
    Path.width,Path.band,Path.rad,Four.dy]
#print axioms thirdNat
#print axioms payment9
end EHReflect.Resolution.ABudgetPhysical885
