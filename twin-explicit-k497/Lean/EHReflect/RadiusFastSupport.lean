import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Lattice support counting, independent of prime-distribution inputs. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset

def activeBand (D i a b : ℕ) : Finset ℕ :=
  (range (D-i)).filter fun j => j ≤ b ∧ a ≤ j+i+1

theorem activeBand_card (D i a b : ℕ) (hab : a ≤ b) :
    (activeBand D i a b).card ≤ b-a+i+2 := by
  have hs : activeBand D i a b ⊆ Icc (a-i-1) b := by
    intro j hj
    have h := (mem_filter.mp hj).2
    exact mem_Icc.mpr ⟨by omega,h.1⟩
  refine (card_le_card hs).trans ?_
  rw [Nat.card_Icc]
  omega

theorem activeSum {D i : ℕ} {A : ℝ} (H : ℕ → ℝ)
    (S : Finset ℕ) (hS : S ⊆ range (D-i))
    (hz : ∀ j ∈ range (D-i), j ∉ S → H j = 0)
    (hA : ∀ j ∈ S, |H j| ≤ A) :
    (∑ j ∈ range (D-i), (H j)^2) ≤ S.card*A^2 := by
  have he : (∑ j ∈ range (D-i), (H j)^2) = ∑ j ∈ S, (H j)^2 := by
    symm
    apply sum_subset hS
    intro j hj hj'
    rw [hz j hj hj',zero_pow (by decide : 2 ≠ 0)]
  rw [he]
  refine (sum_le_sum (g:=fun _ => A^2) fun j hj => ?_).trans_eq ?_
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hA j hj) 2
  · rw [sum_const,nsmul_eq_mul]

theorem activeTwo_card (D i a b c d : ℕ) (hab : a ≤ b) (hcd : c ≤ d) :
    ((activeBand D i a b) ∪ (activeBand D i c d)).card ≤ b-a+(d-c)+2*i+4 := by
  refine (card_union_le _ _).trans ?_
  have h₁ := activeBand_card D i a b hab
  have h₂ := activeBand_card D i c d hcd
  omega

#print axioms activeBand_card
#print axioms activeSum
#print axioms activeTwo_card
end EHReflect.Resolution.Radius

namespace EHReflect.Resolution.Radius
open Finset

theorem harmonic_quarter (k n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    (∑ i ∈ Ico (k*n) ((k+1)*n), 1/(i:ℝ)) ≤ 1/(k:ℝ) := by
  have h (i : ℕ) (hi : i ∈ Ico (k*n) ((k+1)*n)) :
      1/(i:ℝ) ≤ 1/((k:ℝ)*n) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (mem_Ico.mp hi).1
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,
    show (k+1)*n-k*n=n by rw [Nat.succ_mul];omega]
  field_simp
  ring

theorem harmonic_block (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ Ico (4*n) (8*n), 1/(i:ℝ)) ≤ 319/420 := by
  have e1 := sum_Ico_consecutive (f:=fun i : ℕ => 1/(i:ℝ))
    (show 4*n≤5*n by omega) (show 5*n≤6*n by omega)
  have e2 := sum_Ico_consecutive (f:=fun i : ℕ => 1/(i:ℝ))
    (show 4*n≤6*n by omega) (show 6*n≤7*n by omega)
  have e3 := sum_Ico_consecutive (f:=fun i : ℕ => 1/(i:ℝ))
    (show 4*n≤7*n by omega) (show 7*n≤8*n by omega)
  rw [← e3,← e2,← e1]
  norm_num at *
  have h4 := harmonic_quarter 4 n (by decide) hn
  have h5 := harmonic_quarter 5 n (by decide) hn
  have h6 := harmonic_quarter 6 n (by decide) hn
  have h7 := harmonic_quarter 7 n (by decide) hn
  norm_num at h4 h5 h6 h7
  linarith only [h4,h5,h6,h7]

theorem harmonic_dyadic (n m : ℕ) (hn : 0 < n) :
    (∑ i ∈ Ico (4*n) (4*n*2^m), 1/(i:ℝ)) ≤ m*(319/420:ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e := sum_Ico_consecutive (f:=fun i : ℕ => 1/(i:ℝ))
      (show 4*n≤4*n*2^m by exact Nat.le_mul_of_pos_right _ (by positivity))
      (show 4*n*2^m≤4*n*2^(m+1) by
        rw [pow_succ,← mul_assoc]; omega)
    rw [← e]
    have hh := harmonic_block (n*2^m) (by positivity)
    have hEq : 4*n*2^(m+1) = 8*(n*2^m) := by rw [pow_succ];ring
    rw [hEq, mul_assoc 4 n (2^m)]
    push_cast
    rw [mul_assoc 4 n (2^m)] at ih
    linarith only [ih,hh]

theorem inverse_short (K D : ℕ) (hk : 100 ≤ K) (hKD : K ≤ D) :
    (∑ i ∈ Ico K D, 1/(i:ℝ)^2) ≤ (101/100:ℝ)/K := by
  have h (i : ℕ) (hi : i ∈ Ico K D) :
      1/(i:ℝ)^2 ≤ -((101/100:ℝ)/((i:ℝ)+1)) - -((101/100:ℝ)/i) := by
    have h100 : 100 ≤ (i:ℝ) := by exact_mod_cast hk.trans (mem_Ico.mp hi).1
    have hp : 0 < (i:ℝ) := by linarith
    rw [show -((101/100:ℝ)/((i:ℝ)+1)) - -((101/100:ℝ)/i) =
        (101/100:ℝ)/(i*((i:ℝ)+1)) by field_simp;ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh := mul_nonneg hp.le (sub_nonneg.mpr h100)
    nlinarith only [hh]
  refine (sum_le_sum h).trans ?_
  simp_rw [← Nat.cast_succ]
  rw [sum_Ico_sub (fun i : ℕ => -((101/100:ℝ)/i)) hKD,sub_neg_eq_add]
  exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity : 0 ≤ (101/100:ℝ)/D))

#print axioms harmonic_block
#print axioms harmonic_dyadic
#print axioms inverse_short
end EHReflect.Resolution.Radius

namespace EHReflect.Resolution.Radius
open Finset

theorem support_short_sum (D K W h : ℕ) (B : ℝ) (hD : 0 < D) :
    (∑ i ∈ range K, (1/(i:ℝ)^2)*((W+h*i+2*h:ℕ):ℝ)*(B*(i/D))^2) ≤
      (B/(D:ℝ))^2*((K:ℝ)*(W+2*h)+(h:ℝ)*K^2/2) := by
  have hterm (i : ℕ) (hi : i ∈ range K) :
      (1/(i:ℝ)^2)*((W+h*i+2*h:ℕ):ℝ)*(B*(i/D))^2 ≤
        (B/(D:ℝ))^2*(((W+2*h:ℕ):ℝ)+(h:ℝ)*i) := by
    by_cases hz : i=0
    · subst i
      simp
      positivity
    have hi' : (i:ℝ) ≠ 0 := by exact_mod_cast hz
    have hD' : (D:ℝ) ≠ 0 := by positivity
    push_cast
    apply le_of_eq
    field_simp [hi',hD']
    ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  have hs : (∑ i ∈ range K, (i:ℝ)) ≤ (K:ℝ)^2/2 := by
    have hh : 2*(∑ i ∈ range K, (i:ℝ)) = (K:ℝ)*((K:ℝ)-1) := by
      clear hterm
      induction K with
      | zero => simp
      | succ K ih =>
        rw [sum_range_succ,Nat.cast_succ]
        linarith only [ih]
    nlinarith only [hh,Nat.cast_nonneg (α:=ℝ) K]
  push_cast
  gcongr
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) h)

theorem support_long_sum (D K W h : ℕ) (C : ℝ) (hk : 100 ≤ K) (hKD : K≤D)
    (H : ℝ) (hh : (∑ i ∈ Ico K D,1/(i:ℝ)) ≤ H) :
    (∑ i ∈ Ico K D, (1/(i:ℝ)^2)*((W+h*i+2*h:ℕ):ℝ)*C^2) ≤
      C^2*((W+2*h:ℕ)*(101/100:ℝ)/K+(h:ℝ)*H) := by
  have he : (∑ i ∈ Ico K D, (1/(i:ℝ)^2)*((W+h*i+2*h:ℕ):ℝ)*C^2) =
      ∑ i ∈ Ico K D, C^2*((W+2*h:ℕ)*(1/(i:ℝ)^2)+(h:ℝ)*(1/i)) := by
    apply sum_congr rfl
    intro i hi
    have hp : 0 < i := by have := (mem_Ico.mp hi).1; omega
    have hp' : (i:ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [he,← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hi := mul_le_mul_of_nonneg_left (inverse_short K D hk hKD)
    (Nat.cast_nonneg (α:=ℝ) (W+2*h))
  have hj := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) h)
  convert add_le_add hi hj using 1 <;> ring

#print axioms support_short_sum
#print axioms support_long_sum
end EHReflect.Resolution.Radius
