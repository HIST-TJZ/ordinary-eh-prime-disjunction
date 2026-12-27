import EHReflect.K91ThirdDepth
import EHReflect.K91SharpFirst
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset
set_option maxHeartbeats 0

def sharpSigma (a b : ℕ) : ℝ :=
  if a=0 then (if b=0 then -1 else (3/2)*depthMean b-5/4)
  else if b=0 then (3/2)*depthMean a-5/4 else 2*depthMean (a-1)+2*depthMean (b-1)+1/3

theorem sharpSigma_sym (a b : ℕ) : sharpSigma a b=sharpSigma b a := by
  unfold sharpSigma
  split_ifs <;> ring

theorem sharpSigma_step (a b : ℕ) :
    (∑ j∈range a, sharpSigma j b) + (∑ j∈range b, sharpSigma a j) +
      ((a:ℝ)+b+1)*sharpTau a b-sharpJumpCount a b-1 ≤
      ((a:ℝ)+b+1)*sharpSigma a b := by
  cases a with
  | zero =>
    cases b with
    | zero => norm_num [sharpSigma,sharpTau,sharpJumpCount]
    | succ b =>
      rw [sum_range_succ']
      simp only [sharpSigma,sharpTau,sharpJumpCount,Nat.succ_ne_zero,if_true,if_false,sum_range_zero,
        zero_add,Nat.cast_zero,Nat.cast_succ,sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul]
      have h := depthMean_sum (b+1)
      rw [sum_range_succ',depthMean] at h
      simp only [depthMean] at h
      push_cast at h
      have he : (∑ j∈range b, depthMean (j+1))=(∑ j∈range (b+1),depthMean j) := by rw [sum_range_succ']; simp [depthMean]
      rw [he,depthMean_sum]
      push_cast
      ring_nf
      push_cast
      linarith
  | succ a =>
    cases b with
    | zero =>
      rw [show (∑ j∈range (a+1), sharpSigma j 0)=(∑ j∈range (a+1),sharpSigma 0 j) by
        apply sum_congr rfl
        intro j hj
        exact sharpSigma_sym _ _]
      rw [sum_range_succ']
      simp only [sharpSigma,sharpTau,sharpJumpCount,Nat.succ_ne_zero,if_true,if_false,sum_range_zero,
        add_zero,Nat.cast_zero,Nat.cast_succ,sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul]
      have he : (∑ j∈range a, depthMean (j+1))=(∑ j∈range (a+1),depthMean j) := by rw [sum_range_succ']; simp [depthMean]
      rw [he,depthMean_sum]
      push_cast
      ring_nf
      push_cast
      linarith
    | succ b =>
      rw [sum_range_succ',sum_range_succ']
      simp only [sharpSigma,sharpTau,sharpJumpCount,Nat.succ_ne_zero,if_true,if_false,Nat.add_sub_cancel,
        Nat.cast_succ,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul]
      rw [depthMean_sum,depthMean_sum]
      simp only [depthMean]
      have ha : 1/((a:ℝ)+2)≤1/2 := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        linarith [Nat.cast_nonneg (α:=ℝ) a]
      have hb : 1/((b:ℝ)+2)≤1/2 := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        linarith [Nat.cast_nonneg (α:=ℝ) b]
      have h1 := depthMean_nn a
      have h2 := depthMean_nn b
      nlinarith only [ha,hb,h1,h2]

def sharpSecondPrice (B : ℝ) (r a b : ℕ) : ℝ := B*(sharpTau a b*r+sharpSigma a b)

theorem sharpSecondPrice_step (B : ℝ) (hB : 0≤B) (r a b : ℕ) :
    B*(sharpJumpCount a b*r-1)+
      (∑ j∈range a, sharpSecondPrice B (r+1) (a-1-j) b)+
      (∑ j∈range b, sharpSecondPrice B (r+1) a j) ≤
      (a+b+1:ℕ)*sharpSecondPrice B r a b := by
  rw [show (∑ j∈range a, sharpSecondPrice B (r+1) (a-1-j) b) =
      ∑ j∈range a, sharpSecondPrice B (r+1) j b by
    rw [sum_range_reflect (f:=fun j=>sharpSecondPrice B (r+1) j b)]]
  have ht := sharpTau_sum a b
  have hs := sharpSigma_step a b
  have h := mul_le_mul_of_nonneg_left hs hB
  unfold sharpSecondPrice
  push_cast
  simp only [←mul_sum,mul_add,sum_add_distrib,←sum_mul]
  nlinarith only [h,congrArg (fun x:ℝ=> B*x) ht,congrArg (fun x:ℝ=> B*r*x) ht]

#print axioms sharpSigma_step
#print axioms sharpSecondPrice_step
end EHReflect.Moments.Coupled
