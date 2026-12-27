import EHReflect.Chosen

/-! Exact agreement of the opened and original arithmetic expressions
on every supported squarefree integer. -/
noncomputable section
namespace EHReflect.Arithmetic.Test
open Short Pack Finset Opened

abbrev Labels := Σ _ : List ℕ, Σ _ : ℕ, Slots × Slots
def unpack (z : Labels) : Data := (z.1,z.2.1,z.2.2)
def label (z : Data) : Labels := ⟨z.1,z.2.1,z.2.2⟩

def table (J : Test) (Y Z k : ℕ) (K : Finset ℕ) : Finset Labels :=
  (selections Y k).sigma fun l =>
    (K.filter fun p => J.useY p ∣ Y/l.prod ∧ J.useZ p ∣ Z).sigma fun p =>
      Lane.pairs (Y/l.prod/J.useY p).primeFactors ×ˢ Lane.pairs (Z/J.useZ p).primeFactors

variable {X m Y Z k n : ℕ} {K : Finset ℕ} {z : Data} {J : Test} {o : Mode}

theorem table_mem : label z ∈ J.table Y Z k K ↔ J.chosen Y Z k K z := by
  simp only [table,mem_sigma,mem_product,mem_filter,label,chosen,and_assoc]

theorem actual_table (J : Test) (h : Squarefree Y) (X Z k : ℕ) (K : Finset ℕ) :
    J.actual X k K Y Z =
    ∑ z ∈ J.table Y Z k K, J.coeff X (unpack z) := by
  rw [actual,prefix_words h,table,sum_sigma]
  apply sum_congr rfl
  intro l _
  rw [residual,← sum_filter,mul_sum,sum_sigma]
  apply sum_congr rfl
  intro p _
  rw [Lane.actual_sum,Lane.actual_sum,sum_mul_sum,mul_sum,mul_sum,sum_product]
  apply sum_congr rfl
  intro A _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro B _
  simp only [coeff,unpack]
  ring

theorem index_eq (J : Test) (h : Routed X m (o.Y X n) (o.Z X n))
    (hk : K ⊆ insert 1 (primes X)) (k : ℕ) :
    J.indexSum o X m k K n = J.actual X k K (o.Y X n) (o.Z X n) := by
  rw [actual_table J h.y,indexSum]
  simp only [Mode.event_eq,mul_ite,mul_one,mul_zero,← sum_filter]
  apply sum_bij (fun z _ => label z)
  · intro z hz
    exact table_mem.mpr ((chosen_iff h hk).mp (mem_filter.mp hz))
  · intro a _ b _ h'
    exact congrArg unpack h'
  · intro w hw
    refine ⟨unpack w,mem_filter.mpr ((chosen_iff h hk).mpr (table_mem.mp ?_)),rfl⟩
    exact hw
  · intro _ _
    rfl

#print axioms index_eq
end EHReflect.Arithmetic.Test
