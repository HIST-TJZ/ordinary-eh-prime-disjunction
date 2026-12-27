import EHReflect.EvenEnergy224

noncomputable section
namespace EHReflect.Resolution.EvenBounds224
open Set
open scoped ContDiff
open Even224 (profile conv conv_nonneg conv0_pos profile_smooth profile_even profile_zero)

theorem profile_antitone : AntitoneOn profile (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici (0:ℝ)) profile_smooth.continuous.continuousOn
  · exact (profile_smooth.differentiable (by simp)).differentiableOn
  · intro x hx
    exact EvenSign224.profile_deriv_neg (by
      have hh := interior_subset hx
      exact hh)

theorem profile_bounds (x : ℝ) : 0≤profile x ∧ profile x≤1 := by
  constructor
  · exact div_nonneg (conv_nonneg _) conv0_pos.le
  · have he : profile |x|=profile x := by
      by_cases hx : 0≤x
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg (lt_of_not_ge hx),profile_even]
    rw [← he,← profile_zero]
    exact profile_antitone (mem_Ici.mpr le_rfl) (mem_Ici.mpr (abs_nonneg _)) (abs_nonneg _)

#print axioms profile_bounds
end EHReflect.Resolution.EvenBounds224
