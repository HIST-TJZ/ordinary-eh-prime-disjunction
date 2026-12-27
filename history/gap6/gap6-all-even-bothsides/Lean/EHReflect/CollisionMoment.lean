import EHReflect.CollisionCount

/-! A shifted divisor moment bounds coincidences for every subset
of [0,X]. Divisors of zero form the empty finset in this convention. -/
noncomputable section
namespace EHReflect.Psi
open Finset Short

def H (k X : ℕ) := logOne X ^ (2^(k+1))

theorem H_nn (k X : ℕ) : 0 ≤ H k X := pow_nonneg (logOne_pos _).le _

theorem H_slow (k : ℕ) : Slow (H k) := Slow.log.pow _

theorem shifted_moment (S : Finset ℕ) {X n : ℕ} (hn : n ≤ X) (k : ℕ) :
    ∑ m ∈ S, tau (n-m)^(k+1) ≤ X * H k X := by
  let A := S.filter fun m => m < n
  have he : ∑ m ∈ S, tau (n-m)^(k+1) = ∑ m ∈ A, tau (n-m)^(k+1) := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro m hm h
    have hl : n ≤ m := le_of_not_gt fun hl => h (mem_filter.mpr ⟨hm,hl⟩)
    simp [Nat.sub_eq_zero_of_le hl,tau]
  rw [he]
  have hi : ∀ x ∈ A, ∀ y ∈ A, n-x = n-y → x = y := by
    intro x hx y hy h
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp hy).2
    omega
  have hsub : A.image (fun m => n-m) ⊆ Icc 1 X := by
    intro u hu
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hu
    have h := (mem_filter.mp hm).2
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun d => tau d ^ (k+1)) hsub
    (fun d _ _ => pow_nonneg (tau_nn d) (k+1))
  rw [sum_image hi] at hh
  exact hh.trans (divisor_moment_le _ _)

theorem power_trim {t U : ℝ} (ht : 0 ≤ t) (hU : 0 < U) (k : ℕ) :
    t ≤ U + t^(k+1)/U^k := by
  rcases le_total t U with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · apply le_add_of_nonneg_of_le hU.le
    rw [le_div_iff₀ (by positivity),pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU.le h k) ht

theorem row_moment (S : Finset ℕ) {X n : ℕ} (hn : n ≤ X) {U : ℝ} (hU : 0 < U)
    {k : ℕ} (hu : U^k = Real.sqrt X) :
    ∑ m ∈ S, tau (n-m) ≤ S.card * U + Real.sqrt X * H k X := by
  have hp : 0 < Real.sqrt X := hu ▸ pow_pos hU k
  apply (sum_le_sum (s:=S) fun m _ => power_trim (tau_nn (n-m)) hU k).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div,hu]
  apply add_le_add_left
  rw [div_le_iff₀ hp]
  exact (shifted_moment S hn k).trans_eq (by
    rw [mul_right_comm,Real.mul_self_sqrt (Nat.cast_nonneg X)])

theorem shift_total (I S : Finset ℕ) {X : ℕ} (hn : ∀ n ∈ S, n ≤ X)
    {U : ℝ} (hU : 0 < U) {k : ℕ} (hu : U^k = Real.sqrt X) :
    ∑ q ∈ I, collisions S q ≤ S.card * (S.card * U + Real.sqrt X * H k X) := by
  apply (collisions_total I S).trans
  apply (sum_le_sum (s:=S) fun n h => row_moment S (hn n h) hU hu).trans_eq
  rw [sum_const,nsmul_eq_mul]

theorem proper_total (I : Finset ℕ) {X k : ℕ} (hx : 1 ≤ X) {U : ℝ}
    (hU : 1 ≤ U) (hu : U^k = Real.sqrt X) :
    ∑ q ∈ I, collisions (proper X) q ≤ X * U * (R X * (R X + H k X)) := by
  have hc := proper_bound hx
  have hp := zero_lt_one.trans_le hU
  have hr := (R_pos X).le
  have hh := H_nn k X
  have hs := Real.sqrt_nonneg (X:ℝ)
  apply (shift_total I (proper X) (X:=X) (fun n hn =>
    Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hn).1)) hp hu).trans
  have h₂ : Real.sqrt X * H k X ≤ Real.sqrt X * H k X * U :=
    le_mul_of_one_le_right (mul_nonneg hs hh) hU
  apply (mul_le_mul hc (add_le_add (mul_le_mul_of_nonneg_right hc hp.le) h₂)
    (by positivity) (mul_nonneg hs hr)).trans_eq
  calc
    _ = Real.sqrt X ^ 2 * U * (R X * (R X + H k X)) := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg X)]

#print axioms proper_total
end EHReflect.Psi
