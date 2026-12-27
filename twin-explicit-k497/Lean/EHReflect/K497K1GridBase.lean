import EHReflect.K497K1Adjacent
set_option linter.unusedVariables false
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology Set Finset MeasureTheory Grid Four Mirror Weighted Separate Radius

def pairKernel (g : ℝ→ℝ) (x y : ℝ) := (g x-g y)^2/(y-x)

theorem pairKernel_abs {g : ℝ→ℝ} {B : ℝ} (hB : 0≤B)
    (hLip : ∀ x y,|g x-g y|≤B*|x-y|) (x y : ℝ) : |pairKernel g x y|≤B^2*|y-x| := by
  by_cases hz : y=x
  · simp [pairKernel,hz]
  have hp : 0 < |y-x| := abs_pos.mpr (sub_ne_zero.mpr hz)
  rw [pairKernel,abs_div,abs_of_nonneg (sq_nonneg _)]
  apply (div_le_iff₀ hp).2
  have hs := pow_le_pow_left₀ (abs_nonneg _) (hLip x y) 2
  rw [sq_abs,abs_sub_comm x y] at hs
  exact hs.trans_eq (by ring)

theorem pairKernel_cont {g : ℝ→ℝ} {B : ℝ} (hg : Continuous g) (hB : 0≤B)
    (hLip : ∀ x y,|g x-g y|≤B*|x-y|) : Continuous (Function.uncurry (pairKernel g)) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases he : p.1=p.2
  · rw [Metric.continuousAt_iff]
    intro ε hε
    let δ := ε/(2*B^2+1)
    have hd : 0<δ := by unfold δ;positivity
    refine ⟨δ,hd,fun q hq=>?_⟩
    rw [Real.dist_eq,show Function.uncurry (pairKernel g) p=0 by simp [Function.uncurry,pairKernel,he],sub_zero]
    have hq' : |q.1-q.2|<2*δ := by
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at hq
      have h1 := (le_max_left |q.1-p.1| |q.2-p.2|).trans_lt hq
      have h2 := (le_max_right |q.1-p.1| |q.2-p.2|).trans_lt hq
      have ht := abs_sub_le q.1 p.1 q.2
      rw [he,abs_sub_comm p.2 q.2] at ht
      rw [he] at h1
      linarith only [h1,h2,ht]
    have hd' : B^2*(2*δ)<ε := by
      have hpos : 0<2*B^2+1 := by positivity
      unfold δ
      have heq : B^2*(2*(ε/(2*B^2+1)))=(2*B^2*ε)/(2*B^2+1) := by ring
      rw [heq]
      exact (div_lt_iff₀ hpos).mpr (by nlinarith only [hε])
    exact (pairKernel_abs hB hLip q.1 q.2).trans_lt ((mul_le_mul_of_nonneg_left (by rw [abs_sub_comm];exact hq'.le) (sq_nonneg B)).trans_lt hd')
  · exact (((hg.comp continuous_fst).sub (hg.comp continuous_snd)).pow 2).continuousAt.div
      (continuous_snd.sub continuous_fst).continuousAt (sub_ne_zero.mpr (Ne.symm he))

#print axioms pairKernel_cont
end EHReflect.Resolution.K497
