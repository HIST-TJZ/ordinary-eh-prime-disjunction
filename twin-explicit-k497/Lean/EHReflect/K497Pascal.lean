import EHReflect.K497AtomCert
import EHReflect.RadiusJet11
noncomputable section
namespace EHReflect.Resolution.K497
open Finset Leibniz
set_option maxHeartbeats 1000000
theorem row_choose (f g : ℕ→ℝ) (n i j : ℕ) :
    row f g n i j=∑ k∈range (n+1),(Nat.choose n k:ℝ)*f (i+k)*g (j+n-k) := by
  induction n generalizing i j with
  | zero => simp [row]
  | succ n ih =>
    rw [row,ih,ih]
    have he : (∑ k ∈ range (n+1),(Nat.choose n k:ℝ)*f (i+1+k)*g (j+n-k)) =
       ∑ k ∈ range (n+1),(Nat.choose n k:ℝ)*f (i+(k+1))*g (j+(n+1)-(k+1)) := by
      apply sum_congr rfl
      intro k hk
      rw [show i+1+k=i+(k+1) by omega,show j+n-k=j+(n+1)-(k+1) by omega]
    rw [he]
    conv_rhs => rw [sum_range_succ']
    simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.add_zero,Nat.sub_zero]
    have ha : (∑ k ∈ range (n+1),(Nat.choose (n+1) (k+1):ℝ)*f (i+(k+1))*g (j+(n+1)-(k+1))) =
        (∑ k ∈ range (n+1),(Nat.choose n k:ℝ)*f (i+(k+1))*g (j+(n+1)-(k+1)))+
        ∑ k ∈ range (n+1),(Nat.choose n (k+1):ℝ)*f (i+(k+1))*g (j+(n+1)-(k+1)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro k hk
      rw [Nat.choose_succ_succ',Nat.cast_add]
      ring
    rw [ha]
    have hb : (∑ k∈range (n+1),(Nat.choose n k:ℝ)*f (i+k)*g (j+1+n-k)) =
      (∑ k∈range (n+1),(Nat.choose n (k+1):ℝ)*f (i+(k+1))*g (j+(n+1)-(k+1))) + f i*g (j+(n+1)) := by
      have ht : (∑ k∈range (n+1),(Nat.choose n (k+1):ℝ)*f (i+(k+1))*g (j+(n+1)-(k+1))) =
        ∑ k∈range n,(Nat.choose n (k+1):ℝ)*f (i+(k+1))*g (j+(n+1)-(k+1)) := by
        rw [sum_range_succ,Nat.choose_eq_zero_of_lt (by omega : n<n+1)]
        simp
      rw [ht,sum_range_succ']
      simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.add_zero,Nat.sub_zero]
      rw [show j+1+n=j+(n+1) by omega]
    rw [hb]
    ring
theorem tail_choose (f g : ℕ→ℝ) (n : ℕ) :
    tail f g n 0=∑ k∈range n,(Nat.choose n (k+1):ℝ)*f (k+1)*g (n-(k+1)) := by
  have h:=leading f g n 0
  rw [row_choose,sum_range_succ'] at h
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.zero_add,Nat.sub_zero] at h
  linarith only [h]
end EHReflect.Resolution.K497
