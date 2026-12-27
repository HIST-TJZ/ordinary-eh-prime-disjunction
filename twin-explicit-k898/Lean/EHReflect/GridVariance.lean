import EHReflect.GridDiff

/-! The variance of all pairs on a finite interval, grouped by the distance of the pair. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments

def pairs (D : ℕ) (g : ℕ → ℝ) :=
  ∑ i ∈ range D, ∑ j ∈ range (D-i), (g j-g (j+i))^2

theorem pairs_succ (D : ℕ) (g : ℕ → ℝ) :
    pairs (D+1) g = pairs D (fun x => g (x+1)) +
      ∑ i ∈ range (D+1), (g 0-g i)^2 := by
  have he : pairs D (fun x => g (x+1)) =
      ∑ i ∈ range (D+1), ∑ j ∈ range (D-i), (g (j+1)-g (j+i+1))^2 := by
    rw [sum_range_succ,Nat.sub_self,range_zero,sum_empty,add_zero]
    rfl
  rw [he,← sum_add_distrib,pairs]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show D+1-i=D-i+1 by omega,sum_range_succ']
  simp only [zero_add,show ∀ j, j+1+i=j+i+1 from fun j => by omega]

theorem variance (D : ℕ) (g : ℕ → ℝ) :
    pairs D g + (∑ i ∈ range D, g i)^2 = D * (∑ i ∈ range D, (g i)^2) := by
  induction D generalizing g with
  | zero => simp [pairs]
  | succ D ih =>
    have h := ih (fun x => g (x+1))
    have he : (∑ i ∈ range (D+1), (g 0-g i)^2) = (D:ℝ)*(g 0)^2 -
        2*g 0*(∑ i ∈ range D, g (i+1)) + ∑ i ∈ range D, (g (i+1))^2 := by
      rw [sum_range_succ',sub_self,zero_pow (by decide : 2 ≠ 0),add_zero]
      simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
    rw [pairs_succ,he,sum_range_succ',sum_range_succ',Nat.cast_succ]
    linarith only [h]

def sqEnergy (D : ℕ) (F : ℕ → ℝ) := ∑ i ∈ range D, (step F 1 i)^2

theorem telescope (D : ℕ) (F : ℕ → ℝ) :
    (∑ i ∈ range D, step F 1 i) = F 0-F D := by
  induction D with
  | zero => simp
  | succ D ih => rw [sum_range_succ,ih,step];ring

theorem energy_step (D : ℕ) (F : ℕ → ℝ) :
    (∑ i ∈ range D, sqEnergy (D-i) (step F i)) + (step F D 0)^2 =
      D * sqEnergy D F := by
  have h := variance D (step F 1)
  rw [telescope] at h
  rw [show step F D 0 = F 0-F D by simp [step]]
  unfold sqEnergy
  simp_rw [steps F _ 1]
  exact h

#print axioms pairs_succ
#print axioms variance
#print axioms telescope
#print axioms energy_step
end EHReflect.Grid
