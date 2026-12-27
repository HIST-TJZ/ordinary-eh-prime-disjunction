import EHReflect.RadiusMarkSum
import EHReflect.Radius47FdActual

noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Moments Grid Weighted

theorem mark_even_average (n D : ℕ) (F : ℕ → ℝ) (he : Even n) :
    markedMass n D F = markedMass n D (reflectAverage D F) := by
  unfold markedMass
  congr 1
  apply sum_congr rfl
  intro w hw
  have hp := Grid.mem.mp hw
  have he' : Even w.length := by rwa [hp.1]
  rw [Grid.sq,Grid.sq,fd_even_average w D F hp.2 he']

theorem even_projection_bound (r D : ℕ) (F : ℕ → ℝ) :
    (∑ n ∈ ranks r, markedMass (n+1) D F) ≤
      markedTotal (r+1) D (reflectAverage D F) := by
  have he : (∑ n ∈ ranks r, markedMass (n+1) D F) =
      ∑ n ∈ ranks r, markedMass (n+1) D (reflectAverage D F) := by
    apply sum_congr rfl
    intro n hn
    exact mark_even_average _ _ _ (mem_filter.mp hn).2
  rw [he]
  rw [markedTotal,sum_range_succ']
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => mark_nn _ _ _)).trans (le_add_of_nonneg_right (mark_nn _ _ _))

#print axioms fd_reflection
#print axioms mark_even_average
#print axioms even_projection_bound
end EHReflect.Resolution.Radius
