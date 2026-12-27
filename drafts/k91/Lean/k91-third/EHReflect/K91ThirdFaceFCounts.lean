import EHReflect.K91CorrectedEAnchor
noncomputable section
namespace EHReflect.Moments
open Finset MeasureTheory Set Filter Coupled
set_option maxHeartbeats 0

def Z91 (w : Word) : ℝ := w.count 0
def O91 (w : Word) : ℝ := w.count 1
def chooseZ91 (w : Word) : ℝ := Z91 w*(Z91 w-1)/2

theorem Z91_parent (l r : Word) (n : ℕ) : Z91 (parent l r n)=Z91 (l++r) := by
  simp [Z91,parent,List.count_append,List.count_cons,Nat.succ_ne_zero]
theorem O91_parent (l r : Word) (n : ℕ) : O91 (parent l r n)=O91 (l++r)+(if n=0 then 1 else 0) := by
  unfold O91 parent
  simp only [List.count_append,List.count_cons,beq_iff_eq,Nat.succ_eq_add_one,add_left_inj,Nat.add_right_cancel_iff]
  split_ifs <;> push_cast <;> first | omega | ring
theorem countZ_child91 (l r : Word) (n i : ℕ) (hi : i∈range (n+1)) :
    Z91 (child l r n i)=Z91 (l++r)+(if i=0 then 1 else 0)+(if i=n then 1 else 0) := by
  have hi' := Finset.mem_range.mp hi
  have he : n-i=0 ↔ i=n := by omega
  unfold Z91 child
  simp only [List.count_append,List.count_cons,beq_iff_eq,he]
  split_ifs <;> push_cast <;> ring
theorem countO_child91 (l r : Word) (n i : ℕ) (hi : i∈range (n+1)) :
    O91 (child l r n i)=O91 (l++r)+(if i=1 then 1 else 0)+(if n-i=1 then 1 else 0) := by
  unfold O91 child
  simp only [List.count_append,List.count_cons,beq_iff_eq]
  split_ifs <;> push_cast <;> ring

theorem chooseZ_child91 (l r : Word) (n i : ℕ) (hi : i∈range (n+1)) :
    chooseZ91 (child l r n i)=chooseZ91 (parent l r n)+
      Z91 (l++r)*((if i=0 then 1 else 0)+(if i=n then 1 else 0))+
      (if i=0 ∧ n=0 then 1 else 0) := by
  unfold chooseZ91
  rw [countZ_child91 l r n i hi,Z91_parent]
  split_ifs <;> first | omega | ring

theorem sum_chooseZ91 (l r : Word) (n : ℕ) :
    ∑ i∈range (n+1), chooseZ91 (child l r n i) =
      ((n:ℝ)+1)*chooseZ91 (parent l r n)+2*Z91 (l++r)+(if n=0 then 1 else 0) := by
  rw [sum_congr rfl (fun i hi=>chooseZ_child91 l r n i hi)]
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,←mul_sum]
  rw [show (∑ i∈range (n+1), if i=0 ∧ n=0 then (1:ℝ) else 0)=
      if n=0 then 1 else 0 by
    by_cases h : n=0
    · simp [h]
    · simp [h]]
  simp only [sum_ite_eq',Finset.mem_range,Nat.zero_lt_succ,Nat.lt_succ_self,if_true]
  ring

theorem sum_OZ91 (l r : Word) (n : ℕ) :
    ∑ i∈range (n+1), (O91 (child l r n i)-Z91 (child l r n i)) =
      ((n:ℝ)+1)*(O91 (parent l r n)-Z91 (parent l r n)) - 3*(if n=0 then 1 else 0) := by
  rw [sum_congr rfl (fun i hi=>by rw [countO_child91 l r n i hi,countZ_child91 l r n i hi]),O91_parent,Z91_parent]
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  rw [show (∑ i∈range (n+1), if n-i=1 then (1:ℝ) else 0) =
      if n=0 then 0 else 1 by
    rw [show (∑ i∈range (n+1), if n-i=1 then (1:ℝ) else 0)=
        ∑ i∈range (n+1), if i=1 then (1:ℝ) else 0 by
      simpa only [Nat.add_sub_cancel] using (sum_range_reflect (f:=fun i=>if i=1 then (1:ℝ) else 0) (n+1))]
    simp only [sum_ite_eq',Finset.mem_range]
    cases n <;> simp]
  simp only [sum_ite_eq',Finset.mem_range,Nat.zero_lt_succ,Nat.lt_succ_self,if_true]
  cases n <;> simp <;> ring

#print axioms sum_chooseZ91
#print axioms sum_OZ91
end EHReflect.Moments
