import EHReflect.Valuation
import EHReflect.SmoothEnd

/-! A harmonic mass estimate from a logarithmic first moment. -/
noncomputable section
namespace EHReflect.Short
open Finset
variable {A P : Finset ℕ} {a : ℝ}

theorem wt_limit (h : Down A) (ha : 0 < a) (hh : logWt A ≤ wt A * a) :
    wt A ≤ 2*(1+2*a) := by
  let U := A.filter fun n : ℕ => Real.log n ≤ 2*a
  have hb : wt U ≤ 1+2*a := reciprocal_log U id (Set.injOn_id _)
    (fun n hn => (h n (mem_filter.mp hn).1).1) (by positivity)
    (fun _ hn => (mem_filter.mp hn).2)
  have he : 2*a * wt A ≤ logWt A + 2*a * wt U := by
    unfold U wt logWt
    rw [mul_sum,mul_sum,sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro n _
    split
    · exact le_add_of_nonneg_left (div_nonneg (Real.log_natCast_nonneg n) (by positivity))
    · next hn =>
        rw [add_zero,mul_one_div]
        exact div_le_div_of_nonneg_right (le_of_not_ge hn) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hb ha.le]

theorem wt_bound (h : Down A) (hp : Primes P) (hP : ∀ n ∈ A, n.primeFactors ⊆ P)
    (ha : 0 < a) (hh : cost P ≤ a) : wt A ≤ 2*(1+2*a) :=
  wt_limit h ha ((logWt_le h hp hP).trans (mul_le_mul_of_nonneg_left hh (wt_nn _)))

theorem mass_bound {X : ℕ} {R : Finset ℕ} (hp : Primes P)
    (hP : ∀ n ∈ avoid X R, n.primeFactors ⊆ P)
    (ha : 0 < a) (hh : cost P ≤ a) : mass X R ≤ 2*(1+2*a) :=
  wt_bound (avoid_down X R) hp hP ha hh

theorem mass_main (hP : Primes P) {v x B : ℝ} {F : ℝ → ℝ} {X k : ℕ}
    (hv : 0 < v) (hx : 0 ≤ x) (h : SmoothCost (k+1) B F) {R : Finset ℕ}
    (hh : ∀ n ∈ avoid X R, n.primeFactors ⊆ P) :
    |harm v X R F x - mass X R * F x| ≤ B/v * (mass X R * cost P) := by
  have hl := logWt_le (avoid_down _ _) hP hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (div_nonneg h.nn hv.le))
  rw [mass,harm,logWt,sum_mul,← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro n _
  rw [one_div,inv_mul_eq_div,← sub_div,abs_div,Nat.abs_cast]
  have hh' := h.slope hx (le_add_of_nonneg_right (part_nn hv n))
  rw [add_sub_cancel_left,part] at hh'
  exact (div_le_div_of_nonneg_right hh' (Nat.cast_nonneg n)).trans (le_of_eq (by ring))

#print axioms mass_main
#print axioms mass_bound
end EHReflect.Short
