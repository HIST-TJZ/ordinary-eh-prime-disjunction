import EHReflect.CutsPrefix

/-! The skipped cut contributes no term. The remaining variation has total mass at most two. -/
noncomputable section
namespace EHReflect.Moments.Cuts
open Filter Topology MeasureTheory Set Finset


theorem omit_one {j n : ℕ} (hj : j ≤ n) (g : ℕ → ℝ) :
    ∑ i ∈ range n, g (after i j) = (∑ i ∈ range (n+1), g i) - g j := by
  rw [eq_sub_iff_add_eq,← sum_erase_add _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
  congr 1
  refine sum_bij (fun i _ => after i j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [Finset.mem_range] at hi
    simp only [Finset.mem_erase, Finset.mem_range,after]
    split_ifs <;> omega
  · intro i hi k hk h
    simp only [after] at h
    split_ifs at h <;> omega
  · intro i hi
    simp only [Finset.mem_erase, Finset.mem_range] at hi
    by_cases h : i < j
    · exact ⟨i,Finset.mem_range.mpr (by omega),by simp [after,not_le.mpr h]⟩
    exact ⟨i-1,Finset.mem_range.mpr (by omega),by simp only [after];split_ifs <;> omega⟩

theorem collapse (n : ℕ) (g : ℕ → ℝ) :
    (∑ i ∈ range n, ∑ j ∈ range (n+1), g (after i j)) =
      (n:ℝ) * (∑ i ∈ range (n+1), g i) := by
  rw [sum_comm]
  have h : ∀ j ∈ range (n+1), (∑ i ∈ range n, g (after i j)) =
      (∑ i ∈ range (n+1), g i) - g j :=
    fun _ hj => omit_one (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) g
  rw [sum_congr rfl h,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  ring

variable {n : ℕ} {a v : ℕ → ℝ} {C : ℝ}

theorem endpoint (ha : Monotone a) (hp : ∀ i, 0 ≤ a i)
    (hv : ∀ i ≤ n, |v i| ≤ C) :
    |(∑ i ∈ range n, a i*(v i-v (i+1))) + a n*v n| ≤ a n*C := by
  induction n with
  | zero =>
    rw [sum_range_zero,zero_add,abs_mul,abs_of_nonneg (hp _)]
    exact mul_le_mul_of_nonneg_left (hv _ le_rfl) (hp _)
  | succ n ih =>
    have he : 0 ≤ a (n+1)-a n := sub_nonneg.mpr (ha (Nat.le_succ n))
    have h := ih (fun i hi => hv i (Nat.le_succ_of_le hi))
    have hh := mul_le_mul_of_nonneg_left (hv _ le_rfl) he
    rw [sum_range_succ,show ∀ x : ℝ, x+a n*(v n-v (n+1))+a (n+1)*v (n+1) =
        x+a n*v n+(a (n+1)-a n)*v (n+1) by intro x;ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (a _ - _),abs_of_nonneg he]
    exact (add_le_add h hh).trans_eq (by ring)

theorem variation (ha : Monotone a) (hp : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1)
    (hv : ∀ i ≤ n, |v i| ≤ C) :
    |∑ i ∈ range n, a i*(v i-v (i+1))| ≤ 2*C := by
  have h := endpoint ha hp hv
  have h₁ : |a n*v n| ≤ a n*C := by
    rw [abs_mul,abs_of_nonneg (hp _)]
    exact mul_le_mul_of_nonneg_left (hv _ le_rfl) (hp _)
  have h₂ := mul_le_of_le_one_left ((abs_nonneg _).trans (hv n le_rfl)) (ha' n)
  have h₃ := abs_sub ((∑ i ∈ range n, a i*(v i-v (i+1))) + a n*v n) (a n*v n)
  rw [add_sub_cancel_right] at h₃
  linarith only [h,h₁,h₂,h₃]

#print axioms omit_one
#print axioms collapse
#print axioms variation

end EHReflect.Moments.Cuts
