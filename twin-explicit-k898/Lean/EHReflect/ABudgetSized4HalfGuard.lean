import EHReflect.ABudgetRoughSharp
import EHReflect.SizedGuard

/-! The bound is eventual uniformly in all available positive scales, since the presieve tends to infinity. -/
noncomputable section
namespace EHReflect.Resolution.SizedLimit
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

variable {X : ℕ} {b B D₁ C : ℝ} {F : ℝ → ℝ}

theorem paired_bound4half (hw : Window X (pre X)) (hlog : 32≤Real.log (pre X)) (hb : 0 < b) (hb' : b ≤ 1)
    (hv : 1 ≤ b*Real.log X) (hl : Real.log (pre X) ≤ 2*(b*Real.log X)) (hrough : 1+Real.log (pre X) ≤ b*Real.log X)
    (hF : Ends F) (h : SmoothCost 6 B F)
    (hd : SmoothCost 1 D₁ F) (hB : 132*B ≤ Real.log (pre X)) :
    0 ≤ paired X b F ∧ paired X b F ≤ cap4half D₁/b := by
  have hn := hw.D_pos
  have hl' := hw.log_pos
  have hc : 0 ≤ cap4half D₁ := by unfold cap4half; positivity
  refine ⟨mul_nonneg (factor_pos hw).le (Short.square_nn (prime_large _ _) _ _),?_⟩
  have hs := square4half hw hlog hv (mul_le_of_le_one_left hl'.le hb') hrough hF h hd (by linarith only [hl,hB])
  have he := hs.trans (mul_le_mul_of_nonneg_left (D_lower hw.le) hc)
  rw [paired,factor,div_mul_eq_mul_div,div_le_div_iff₀ hn hb]
  convert he using 1
  ring

#print axioms paired_bound4half
end EHReflect.Resolution.SizedLimit
