import EHReflect.GridLift

/-! Evaluate the full alternating difference before taking a square. Its coefficients are the corresponding integer-lattice differences. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments

def basis (D : ℕ) (w : Word) (t : Parts) : ℝ := D.factorial * mon w t

theorem basis_add (D : ℕ) {j : ℕ} (hj : j ≤ D) (w : Word) (t : Parts) (a : ℝ) :
    basis D (j::w) (a::t) = (D.choose j:ℝ)*a^j*basis (D-j) w t := by
  have he : (D.choose j:ℝ)*j.factorial*(D-j).factorial = D.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  rw [basis,mon_cons,term,basis,← he]
  field_simp
  ring

theorem mono_sum (D : ℕ) (t : Parts) :
    (∑ w ∈ counts t.length D, mon w t) = term D t.sum := by
  induction t generalizing D with
  | nil =>
    cases D with
    | zero => simp [counts,mon]
    | succ D => simp [counts,term]
  | cons a t ih =>
    rw [List.length_cons,List.sum_cons,sum_counts,term_add]
    refine sum_congr rfl ?_
    intro i _
    simp_rw [mon_cons,← mul_sum,ih]

theorem basis_sum (D : ℕ) {t : Parts} (ht : t.sum = 1) :
    (∑ w ∈ counts t.length D, basis D w t) = 1 := by
  simp only [basis,← mul_sum,mono_sum,ht,term,one_pow]
  field_simp

theorem sum_diff {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (f : ι → ℝ → ℝ) (t : Parts) (x : ℝ) :
    diff t (fun v => ∑ j ∈ s, u j * f j v) x =
      ∑ j ∈ s, u j * diff t (f j) x := by
  induction t generalizing x with
  | nil => rfl
  | cons a t ih =>
    rw [diff_cons,ih,ih,← sum_sub_distrib]
    simp only [diff_cons,mul_sub]

theorem evaluate (D : ℕ) (F : ℕ → ℝ) (t : Parts) :
    Q (fun x => poly D F x (t.sum-x)) t =
      ∑ w ∈ counts t.length D, basis D w t * fd w F := by
  induction t generalizing D F with
  | nil =>
    cases D with
    | zero => simp [Q,poly,counts,basis,fd,mon]
    | succ D => simp [Q,poly,counts]
  | cons a t ih =>
    have he : (fun x => poly D F x ((a::t).sum-x) - poly D F (x+a) ((a::t).sum-(x+a))) =
        fun x => ∑ j ∈ range (D+1), ((D.choose j:ℝ)*a^j)*poly (D-j) (step F j) x (t.sum-x) := by
      funext x
      rw [List.sum_cons,show a+t.sum-x=t.sum-x+a by ring,show a+t.sum-(x+a)=t.sum-x by ring,
        lift_gap]
      simp only [mul_assoc]
    rw [Q_cons_diff,he,List.length_cons,sum_counts,Q]
    rw [sum_diff _ _ (fun j x => poly (D-j) (step F j) x (t.sum-x))]
    refine sum_congr rfl ?_
    intro j hj
    rw [← Q,ih,mul_sum]
    refine sum_congr rfl ?_
    intro w _
    rw [basis_add D (Nat.le_of_lt_succ (mem_range.mp hj)),fd]
    simp only [mul_assoc]

#print axioms basis_add
#print axioms mono_sum
#print axioms basis_sum
#print axioms sum_diff
#print axioms evaluate
end EHReflect.Grid
