import EHReflect.K91ParityLaw
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset Grid

def plus91 (k : ℕ) : ℝ := if k=0 then 1 else if k=1 then 0 else 1/4
def minus91 (k : ℕ) : ℝ := ((1:ℝ)-k)/(2:ℝ)^k

theorem ap_plus_minus91 (k : ℕ) (p : Bool) :
    ap91 k p = (plus91 k + (if p then -1 else 1)*minus91 k)/2 := by
  rcases k with _|(_|k)
  · cases p <;> norm_num [ap91,plus91,minus91]
  · cases p <;> norm_num [ap91,plus91,minus91]
  · have h : k+1+1≠0 := by omega
    have h' : k+1+1≠1 := by omega
    simp only [ap91,plus91,h,h',if_false,minus91,pow_succ]
    ring

theorem qSum91 (n : ℕ) :
    (∑ j ∈ range n, q91 (j+1)) = (n:ℝ)-2+2/(2:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,ih]
    simp only [q91,show n+1≠0 by omega,if_false,zpow_one,pow_succ,Nat.cast_succ]
    field_simp
    ring

theorem plusMass91 (k : ℕ) :
    (k:ℝ)*plus91 k = ∑ i ∈ range (k+1), q91 i * plus91 (k-i) := by
  rcases k with _|(_|k)
  · norm_num [plus91,q91_zero]
  · norm_num [plus91,q91_zero,q91_one,Finset.sum_range_succ]
  · rw [sum_range_succ,sum_range_succ,sum_range_succ']
    have haux :
        (∑ x ∈ range k, q91 (x+1) * plus91 (k+1+1-(x+1))) =
           (∑ x ∈ range k, q91 (x+1))/4 := by
      rw [sum_div]
      apply sum_congr rfl
      intro x hx
      have h := mem_range.mp hx
      unfold plus91
      rw [if_neg (by omega : k+1+1-(x+1)≠0),if_neg (by omega : k+1+1-(x+1)≠1)]
      ring
    rw [haux,qSum91]
    simp only [q91_zero,zero_mul,add_zero,show k+1+1-(k+1)=1 by omega,Nat.sub_self,
      plus91,show k+1+1≠0 by omega,show k+1+1≠1 by omega,if_false,if_true,
      mul_zero,mul_one,q91, zpow_one, pow_succ,Nat.cast_succ]
    field_simp
    ring

theorem geomPower91 (k : ℕ) :
    (∑ j ∈ range k,(2:ℝ)^(j+1)) = 2*(2^k-1) := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [sum_range_succ,ih,pow_succ]; ring

theorem weightedGeom91 (k : ℕ) :
    (∑ j ∈ range k,(2:ℝ)^(j+1)*(2-(k:ℝ)+j)) = 2*k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have h : (∑ j ∈ range k, (2:ℝ)^(j+1)*(2-((k:ℝ)+1)+j)) =
        (∑ j ∈ range k,(2:ℝ)^(j+1)*(2-(k:ℝ)+j)) -
        ∑ j ∈ range k,(2:ℝ)^(j+1) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro j hj
      ring
    rw [h,ih,geomPower91,pow_succ]
    ring

theorem minusMass91 (k : ℕ) :
    (k:ℝ)*minus91 k = -∑ i ∈ range (k+1), q91 i * minus91 (k-i) := by
  apply mul_right_cancel₀ (show (2:ℝ)^k ≠ 0 by positivity)
  rw [neg_mul, sum_mul,sum_range_succ']
  simp only [q91_zero,zero_mul,add_zero]
  have hh (j : ℕ) (hj : j ∈ range k) :
      q91 (j+1)*minus91 (k-(j+1))*2^k =
        ((2:ℝ)^(j+1)-2)*(2-k+j) := by
    have hj' := mem_range.mp hj
    have he : (2:ℝ)^k=2^(j+1)*2^(k-(j+1)) := by rw [← pow_add,show j+1+(k-(j+1))=k by omega]
    rw [he]
    simp only [q91,show j+1≠0 by omega,if_false,zpow_one,minus91]
    rw [Nat.cast_sub (by omega : j+1≤k),Nat.cast_add,Nat.cast_one]
    field_simp
    ring_nf
    simp
  rw [sum_congr rfl hh]
  have haux : (∑ j ∈ range k, ((2:ℝ)^(j+1)-2)*(2-k+j)) =
      (∑ j ∈ range k,(2:ℝ)^(j+1)*(2-k+j)) -
      2*(∑ j ∈ range k, (2-(k:ℝ)+j)) := by
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    ring
  rw [haux,weightedGeom91,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  have hs := sum_up k
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hs
  unfold minus91
  field_simp
  linarith only [hs]

theorem apMass91 (k : ℕ) (p : Bool) :
    (k:ℝ)*ap91 k p = ∑ i ∈ range (k+1), q91 i * ap91 (k-i) (!p) := by
  simp only [ap_plus_minus91]
  have h1 := plusMass91 k
  have h2 := minusMass91 k
  have he (a : ℝ) : (∑ i ∈ range (k+1), q91 i * ((plus91 (k-i)+a*minus91 (k-i))/2)) =
      ((∑ i ∈ range (k+1), q91 i*plus91 (k-i)) + a*(∑ i ∈ range (k+1), q91 i*minus91 (k-i)))/2 := by
    rw [mul_sum,← sum_add_distrib,sum_div]
    apply sum_congr rfl
    intro i hi
    ring
  cases p
  · simp only [Bool.false_eq_true,if_false,Bool.not_false,if_true]
    rw [he]
    linarith only [h1,h2]
  · simp only [if_true,Bool.not_true,Bool.false_eq_true,if_false]
    rw [he]
    linarith only [h1,h2]

#print axioms apMass91
end EHReflect.Moments.Coupled
