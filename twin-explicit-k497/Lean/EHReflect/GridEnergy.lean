import EHReflect.GridVariance

/-! A factorially weighted count-lattice square is controlled by the one-dimensional energy with constant one. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments

def mass (n D : ℕ) (F : ℕ → ℝ) := (∑ w ∈ counts n D, sq F w)/(n.factorial:ℝ)

def total (r D : ℕ) (F : ℕ → ℝ) := ∑ n ∈ range r, mass n D F

theorem mass_nn (n D : ℕ) (F : ℕ → ℝ) : 0 ≤ mass n D F := by
  exact div_nonneg (sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

theorem mass_first (D : ℕ) (F : ℕ → ℝ) :
    mass 0 D F = if D=0 then (F 0)^2 else 0 := by
  by_cases h : D = 0 <;> simp [mass,counts,h,sq,fd]

theorem mass_zero (n : ℕ) (F : ℕ → ℝ) : mass (n+1) 0 F = 0 := by
  rw [mass,sum_counts]
  simp [sq]

theorem total_zero (r : ℕ) (F : ℕ → ℝ) : total r 0 F ≤ (F 0)^2 := by
  cases r with
  | zero => simp [total,sq_nonneg]
  | succ r => simp [total,sum_range_succ',mass_zero,mass_first]

theorem mass_step (n D : ℕ) (F : ℕ → ℝ) :
    (D:ℝ)*mass (n+1) D F =
      ∑ i ∈ range (D+1), mass n (D-i) (step F i) := by
  unfold mass
  rw [← mul_div_assoc,mark _ _ (sq_symm F),sum_counts]
  simp_rw [mark_cons]
  rw [← sum_div,Nat.factorial_succ,Nat.cast_mul]
  have hn : (↑(n+1):ℝ) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hn]

theorem total_step {D : ℕ} (hD : 0 < D) (r : ℕ) (F : ℕ → ℝ) :
    (D:ℝ)*total (r+1) D F =
      ∑ i ∈ range (D+1), total r (D-i) (step F i) := by
  unfold total
  rw [sum_range_succ',mass_first,if_neg hD.ne',add_zero,mul_sum]
  simp_rw [mass_step]
  rw [sum_comm]

theorem total_bound {D : ℕ} (hD : 0 < D) (r : ℕ) (F : ℕ → ℝ) :
    total r D F ≤ sqEnergy D F := by
  induction r generalizing D F with
  | zero =>
    simp only [total,range_zero,sum_empty,sqEnergy]
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  | succ r ih =>
    apply le_of_mul_le_mul_left _ (show 0 < (D:ℝ) by positivity)
    rw [total_step hD,sum_range_succ,Nat.sub_self,← energy_step]
    refine add_le_add (sum_le_sum ?_) (total_zero _ _)
    intro j hj
    exact ih (Nat.sub_pos_of_lt (mem_range.mp hj)) _

#print axioms mass_nn
#print axioms mass_first
#print axioms mass_zero
#print axioms total_zero
#print axioms mass_step
#print axioms total_step
#print axioms total_bound
end EHReflect.Grid
