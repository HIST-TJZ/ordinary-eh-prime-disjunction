import EHReflect.DensitySign
import EHReflect.TriInside

/-! The third degree completion gives the second marked difference exactly. -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Filter Set

variable {a : Parts → ℝ} {M y : ℝ} {l : Parts}

theorem symmetric_slice (ha : AllTests a) (hs : SymmetricTest a)
    (hy : y ∈ Icc (0:ℝ) 1) (hl : inBox l) :
    (∫ u in (0:ℝ)..y, u*a (u::(y-u)::l)) = y/2*branch 0 a (y::l) := by
  have hh := ((ha (l.length+2)).mark_test 0).fork_int (Nat.zero_le l.length)
    (t:=y::l) rfl (hl.cons hy)
  have hh' := ((ha (l.length+2)).mark_test 1).fork_int (Nat.zero_le l.length)
    (t:=y::l) rfl (hl.cons hy)
  simp only [mark,List.getD_cons_zero,List.getD_cons_succ,fork_zero] at hh hh'
  have he : (∫ u in (0:ℝ)..y, (y-u)*a (u::(y-u)::l)) =
      ∫ u in (0:ℝ)..y, u*a (u::(y-u)::l) := by
    rw [← reflect_int (g:=fun u => (y-u)*a (u::(y-u)::l))]
    apply intervalIntegral.integral_congr
    intro u _
    simp only [sub_sub_cancel]
    rw [hs _ _ (List.Perm.swap u (y-u) l)]
  have h₀ : (∫ u in (0:ℝ)..y, u*a (u::(y-u)::l)) +
      (∫ u in (0:ℝ)..y, (y-u)*a (u::(y-u)::l)) = y*branch 0 a (y::l) := by
    rw [← intervalIntegral.integral_add hh hh',branch_zero,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    ring
  rw [he] at h₀
  linarith

theorem quad_branch (ha : AllTests a) (hs : SymmetricTest a) (M : ℝ)
    (hy : y ∈ Icc (0:ℝ) 1) (hl : inBox l) :
    branch 0 (quad M a) (y::l) + y*quad M a (y::l) = cubic M a (y::l) := by
  have h₁ := ((ha (l.length+2)).mark_test 0).fork_int (Nat.zero_le l.length)
    (t:=y::l) rfl (hl.cons hy)
  simp only [mark,List.getD_cons_zero,fork_zero] at h₁
  have h₂ := ((ha (l.length+3)).branch_test (show 0 < l.length+2 by omega)).fork_int
    (Nat.zero_le l.length) (t:=y::l) rfl (hl.cons hy)
  simp only [List.getD_cons_zero,fork_zero] at h₂
  have h₃ : IntervalIntegrable (fun u : ℝ => 2*u*M) volume 0 y :=
    ((continuous_const.mul continuous_id').mul continuous_const).intervalIntegrable _ _
  rw [branch_zero]
  simp only [quad,firstVal,List.getD_cons_zero]
  rw [intervalIntegral.integral_sub (h₁.add h₂) h₃,intervalIntegral.integral_add h₁ h₂,
    symmetric_slice ha hs hy hl,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul,integral_id]
  have h₄ : (∫ u in (0:ℝ)..y, branch 0 a (u::(y-u)::l)) =
      branch 0 (branch 0 a) (y::l) := (branch_zero _ _ _).symm
  rw [h₄,cubic,firstVal,List.getD_cons_zero]
  ring

theorem error_twice (ha : AllTests a) (hs : SymmetricTest a) (M : ℝ)
    (hy : y ∈ Icc (0:ℝ) 1) (hl : inBox l) :
    error (error (signed M a)) (y::l) = (-1:ℝ)^(y::l).length * cubic M a (y::l) := by
  have he : branch 0 (error (signed M a)) (y::l) =
      (-1:ℝ)^(y::l).length * branch 0 (quad M a) (y::l) := by
    rw [branch_zero,branch_zero,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hy.1] at hu
    have h₁ : u ∈ Icc (0:ℝ) 1 := ⟨hu.1,hu.2.trans hy.2⟩
    have h₂ : y-u ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hu.2,(sub_le_self _ hu.1).trans hy.2⟩
    dsimp only
    rw [error_signed ha M h₁ (hl.cons h₂)]
    simp only [List.length_cons,pow_succ]
    ring
  change branch 0 (error (signed M a)) (y::l) - mark 0 (error (signed M a)) (y::l) = _
  rw [he,mark,List.getD_cons_zero,error_signed ha M hy hl,← quad_branch ha hs M hy hl]
  ring

#print axioms error_twice
end EHReflect.Moments
