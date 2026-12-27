import EHReflect.K91ThirdRecurrence
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset
set_option maxHeartbeats 0

def sharpTau (a b : ℕ) : ℝ := if a=0 then (if b=0 then 1 else 3/2) else (if b=0 then 3/2 else 2)
def sharpJumpCount (a b : ℕ) : ℝ := 1 + (if a=0 then 0 else 1) + (if b=0 then 0 else 1)

theorem sharpTau_upper (a b : ℕ) : sharpTau a b≤2 := by
  unfold sharpTau
  split <;> split <;> norm_num

theorem sharpTau_sum (a b : ℕ) :
    sharpJumpCount a b +
      (∑ j∈range a, sharpTau j b) + (∑ j∈range b, sharpTau a j) =
      ((a:ℝ)+b+1)*sharpTau a b := by
  cases a with
  | zero =>
    cases b with
    | zero => norm_num [sharpTau,sharpJumpCount]
    | succ b =>
      rw [sum_range_succ']
      simp [sharpTau,sharpJumpCount,sum_const]
      ring
  | succ a =>
    cases b with
    | zero =>
      rw [sum_range_succ']
      simp [sharpTau,sharpJumpCount,sum_const]
      ring
    | succ b =>
      rw [sum_range_succ',sum_range_succ']
      simp [sharpTau,sharpJumpCount,sum_const]
      ring

theorem sharpTau_step (A : ℝ) (r a b : ℕ) :
    A*sharpJumpCount a b + (∑ j∈range a, A*sharpTau (a-1-j) b) +
      (∑ j∈range b, A*sharpTau a j) = (a+b+1:ℕ)*(A*sharpTau a b) := by
  rw [show (∑ j∈range a, A*sharpTau (a-1-j) b) =
      ∑ j∈range a, A*sharpTau j b by rw [sum_range_reflect (f:=fun j=>A*sharpTau j b)]]
  simp only [←mul_sum,Nat.cast_add,Nat.cast_one]
  linear_combination A*sharpTau_sum a b

theorem sharp_first_span {F : Word→ℝ} {N : ℕ} {A : ℝ} (hA : 0≤A)
    (h : Bounded F N A 0) (l r : Word) (a b : ℕ)
    (hg : grade (node l r (a+b+1))≤N) : |span F l r a b|≤2*A := by
  have hjump : ∀ l r a b, grade (node l r (a+b+1))≤N →
      |jump F l (b::r) a + jump F (l++[a]) r b - jump F l r (a+b+1)|≤A*sharpJumpCount a b := by
    intro l r a b hg
    have he : node (l++[a]) r b = pair l r a b := by simp [node,pair]
    have h1 := h l (b::r) a (by change grade (pair l r a b)≤N; rw [pair_grade]; exact hg)
    have h2 := h (l++[a]) r b (by rw [he,pair_grade]; exact hg)
    have h3 := h l r (a+b+1) hg
    simp only [zero_mul,add_zero] at h1 h2 h3
    cases a <;> cases b <;> simp only [sharpJumpCount,Nat.succ_ne_zero,if_false,if_true,jump_zero,zero_add,add_zero] at h3 ⊢
    · simpa only [zero_sub,abs_neg,mul_one,Nat.zero_add,Nat.add_zero] using h3
    · exact (abs_sub _ _).trans (by linarith only [h2,h3])
    · exact (abs_sub _ _).trans (by linarith only [h1,h3])
    · exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith only [h1,h2,h3])
  refine (compare_third_potential (V:=fun _ a b=>A*sharpTau a b)
    (J:=fun _ a b=>A*sharpJumpCount a b) hjump (fun r a b=>(sharpTau_step A r a b).le) l r a b hg).trans ?_
  exact (mul_le_mul_of_nonneg_left (sharpTau_upper a b) hA).trans_eq (by ring)

#print axioms sharp_first_span
end EHReflect.Moments.Coupled
