import EHReflect.ShortKernel

/-! Exact Selberg diagonalization on a finite Boolean lattice.
The sign of a Möbius column disappears only after the two slots of
that same column have been paired. -/
noncomputable section
namespace EHReflect.Short
open Finset
variable {P U S T : Finset ℕ}

def tot (U : Finset ℕ) := ∏ p ∈ U, ((p:ℝ)-1)
def above (P : Finset ℕ) (f : Finset ℕ → ℝ) (U : Finset ℕ) :=
  ∑ S ∈ P.powerset, if U ⊆ S then f S else 0

theorem tot_nn (h : Primes U) : 0 ≤ tot U :=
  prod_nonneg fun _ he => sub_nonneg.mpr (by exact_mod_cast (h _ he).pos)

theorem tot_le (h : Primes U) : tot U ≤ val U := by
  rw [val,Nat.cast_prod]
  exact prod_le_prod (fun _ he => sub_nonneg.mpr (by exact_mod_cast (h _ he).pos))
    fun _ _ => sub_le_self _ zero_le_one

theorem tot_sum (S : Finset ℕ) : ∑ U ∈ S.powerset, tot U = val S := by
  simp only [tot,← prod_add_one,sub_add_cancel,val,Nat.cast_prod]

theorem inter_value (hS : S ⊆ P) (T : Finset ℕ) (f : Finset ℕ → ℝ) :
    f S * f T * val (S ∩ T) = ∑ U ∈ P.powerset, tot U *
      ((if U ⊆ S then f S else 0) * (if U ⊆ T then f T else 0)) := by
  have hu : (S ∩ T).powerset ⊆ P.powerset :=
    powerset_mono.mpr (Subset.trans inter_subset_left hS)
  rw [← tot_sum,mul_sum]
  have he : ∑ U ∈ (S ∩ T).powerset, tot U *
      ((if U ⊆ S then f S else 0) * (if U ⊆ T then f T else 0)) =
      ∑ U ∈ P.powerset, tot U *
      ((if U ⊆ S then f S else 0) * (if U ⊆ T then f T else 0)) := by
    apply sum_subset hu
    intro U _ hn
    by_cases hs : U ⊆ S
    · have ht : ¬ U ⊆ T := fun ht => hn (mem_powerset.mpr (subset_inter hs ht))
      simp only [if_neg ht,mul_zero]
    · simp only [if_neg hs,zero_mul,mul_zero]
  rw [← he]
  apply sum_congr rfl
  intro U hU
  have h := mem_powerset.mp hU
  rw [if_pos (Subset.trans h inter_subset_left),if_pos (Subset.trans h inter_subset_right),mul_comm]

theorem diagonal (P : Finset ℕ) (f : Finset ℕ → ℝ) :
    ∑ S ∈ P.powerset, ∑ T ∈ P.powerset, f S * f T * val (S ∩ T) =
      ∑ U ∈ P.powerset, tot U * (above P f U)^2 := by
  simp only [above,pow_two,sum_mul_sum]
  simp only [mul_sum]
  rw [← sum_product' P.powerset P.powerset (fun S T => f S * f T * val (S ∩ T))]
  have he : ∀ U, ∑ S ∈ P.powerset, ∑ T ∈ P.powerset, tot U *
      ((if U ⊆ S then f S else 0) * (if U ⊆ T then f T else 0)) =
      ∑ z ∈ P.powerset ×ˢ P.powerset, tot U *
      ((if U ⊆ z.1 then f z.1 else 0) * (if U ⊆ z.2 then f z.2 else 0)) :=
    fun _ => by rw [sum_product]
  simp_rw [he]
  rw [sum_comm (s:=P.powerset) (t:=P.powerset ×ˢ P.powerset)]
  apply sum_congr rfl
  intro z hz
  exact inter_value (mem_powerset.mp (mem_product.mp hz).1) _ _

theorem subset_above (h : U ⊆ P) (f : Finset ℕ → ℝ) :
    above P f U = ∑ V ∈ (P \ U).powerset, f (U ∪ V) := by
  rw [above,← sum_filter]
  refine sum_bij' (fun S _ => S \ U) (fun V _ => U ∪ V) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    have ha := mem_powerset.mp (mem_filter.mp hS).1
    exact mem_powerset.mpr fun p hp =>
      mem_sdiff.mpr ⟨ha (mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2⟩
  · intro V hV
    have hv : V ⊆ P := Subset.trans (mem_powerset.mp hV) sdiff_subset
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset h hv),subset_union_left⟩
  · intro S hS
    exact union_sdiff_of_subset (mem_filter.mp hS).2
  · intro V hV
    exact union_sdiff_cancel_left (disjoint_left.mpr fun _ hp he =>
      (mem_sdiff.mp (mem_powerset.mp hV he)).2 hp)
  · intro S hS
    exact congrArg f (union_sdiff_of_subset (mem_filter.mp hS).2).symm

#print axioms diagonal
#print axioms subset_above
end EHReflect.Short
