import EHReflect.K497RankedEnergy
set_option linter.unusedVariables false
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology Set Finset MeasureTheory Grid Four Mirror Weighted Separate Radius

def diffKernel (g : ℝ→ℝ) (x h : ℝ) := (g x-g (x+h))^2/h
theorem kernel_abs {g : ℝ→ℝ} {B x h : ℝ} (hB : 0≤B) (hh : 0≤h)
    (hLip : |g x-g (x+h)|≤B*h) : |diffKernel g x h|≤B^2*h := by
  by_cases hz : h=0
  · simp [diffKernel,hz]
  have hp : 0<h := lt_of_le_of_ne hh (Ne.symm hz)
  rw [diffKernel,abs_of_nonneg (div_nonneg (sq_nonneg _) hh)]
  apply (div_le_iff₀ hp).2
  have hs := pow_le_pow_left₀ (abs_nonneg _) hLip 2
  rw [sq_abs] at hs
  exact hs.trans_eq (by ring)

theorem weighted_triangle {g : ℝ→ℝ} (hg : Continuous g) {B : ℝ} (hB : 0≤B)
    (hLip : ∀ x∈Icc (0:ℝ) 2,∀ y∈Icc (0:ℝ) 2,|g x-g y|≤B*|x-y|) :
    let H := fun h=>EHReflect.energy (1-h) (stepDiff g h)/h
    IntervalIntegrable H volume 0 1 ∧
      (∫ h in (0:ℝ)..1,H h)=∫ x in (0:ℝ)..1,∫ y in x..1,(g x-g y)^2/(y-x) := by
  dsimp only
  have hm : Measurable (Function.uncurry (diffKernel g)) :=
    ((hg.measurable.comp measurable_fst).sub (hg.measurable.comp (measurable_fst.add measurable_snd))).pow_const 2 |>.div measurable_snd
  have hi : BoxIntegrable 1 (diffKernel g) := rect_int hm (C:=B^2) fun x hx h hh => by
    have hx' : x∈Icc (0:ℝ) 2 := ⟨hx.1,by linarith only [hx.2]⟩
    have hy : x+h∈Icc (0:ℝ) 2 := ⟨by linarith only [hx.1,hh.1],by linarith only [hx.2,hh.2]⟩
    have hL := hLip x hx' (x+h) hy
    rw [show x-(x+h)= -h by ring,abs_neg,abs_of_nonneg hh.1] at hL
    exact (kernel_abs hB hh.1 hL).trans (mul_le_of_le_one_right (sq_nonneg _) hh.2)
  obtain ⟨_,hr,heq⟩ := tri_down (by norm_num : (0:ℝ)≤1) hi
  have eh (h : ℝ) : (∫ x in (0:ℝ)..1-h,diffKernel g x h)=EHReflect.energy (1-h) (stepDiff g h)/h := by
    unfold diffKernel EHReflect.energy stepDiff
    rw [intervalIntegral.integral_div]
  have ex (x : ℝ) : (∫ h in (0:ℝ)..1-x,diffKernel g x h)=∫ y in x..1,(g x-g y)^2/(y-x) := by
    have he : diffKernel g x = fun h=> (fun y:ℝ=>(g x-g y)^2/(y-x)) (h+x) := by funext h;unfold diffKernel;rw [add_comm x h];congr 2;ring
    rw [he,intervalIntegral.integral_comp_add_right]
    simp
  simp_rw [eh] at hr heq
  simp_rw [ex] at heq
  exact ⟨hr,heq.symm⟩

#print axioms weighted_triangle
end EHReflect.Resolution.K497
