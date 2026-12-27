import EHReflect.ShortRates
noncomputable section
namespace EHReflect.Resolution.ShortShift
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff
open Weighted Separate Leibniz

theorem peak220 : Up 2 (fourthPeak (quotCap 5)) 220 := by
  constructor <;> norm_num [fourthPeak, fourthRun, startCost, quotCap]

theorem odd70 : Up 2 (oddCost prices.A) 70 := by
  constructor <;> norm_num [oddCost, prices, amount, Completion.budget]

def thirdExactConstant : ℝ := 3*sqConst (quotCap 5)*(shieldCost/(1/64)*4)
theorem thirdExactBound : Up 2 (thirdExactConstant+1) 156 := by
  constructor <;> norm_num [thirdExactConstant, shieldCost, sqConst, quotCap, max_def]

theorem third156 (m : ℕ) (hm : 1 ≤ m) : Up 2 (prices.thirdCost (2^m)) (156+64*(m:ℤ)) := by
  let f := width (2^m)
  have hf := (width_pos (pairGe hm))
  have hf1 : f ≤ 1 := (wide m).leOne (by omega)
  have hnon : 0 ≤ prices.thirdCost (2^m) := by
    change 0 ≤ 3*(sqConst (quotCap 5)/f)*(shieldCost/(1/64)*4)+1
    unfold shieldCost sqConst
    positivity
  have ht : prices.thirdCost (2^m) ≤ (thirdExactConstant+1)/f := by
    change 3*(sqConst (quotCap 5)/f)*(shieldCost/(1/64)*4)+1 ≤ _
    rw [le_div_iff₀ hf]
    have he : (3*(sqConst (quotCap 5)/f)*(shieldCost/(1/64)*4)+1)*f = thirdExactConstant+f := by
      unfold thirdExactConstant
      field_simp [hf.ne']
    rw [he]
    linarith
  exact ⟨le_rfl, hnon, ht.trans (((thirdExactBound.div (deep m)).raise (by omega)).hi)⟩

theorem fourth263 (m u : ℕ) : Up 2 (major prices.A (width (2^m)) (Weighted.sieve u))
    (263+(u:ℤ)+64*m) := by
  have hu := peak220.mul ((upOne le_rfl).div (deep m))
  exact (((rate.div (sieveLo u)).mul hu).add (upOne le_rfl)).raise (by omega)
#print axioms peak220
#print axioms odd70
#print axioms third156
#print axioms fourth263
end EHReflect.Resolution.ShortShift
