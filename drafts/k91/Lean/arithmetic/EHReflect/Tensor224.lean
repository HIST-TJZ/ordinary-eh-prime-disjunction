import EHReflect.CrossLane224
noncomputable section
namespace EHReflect.Short
open Finset
variable {P U S T : Finset ℕ}
theorem inter_value224 (hS : S ⊆ P) (T : Finset ℕ) (f g : Finset ℕ → ℝ) :
    f S * g T * val (S ∩ T) = ∑ U ∈ P.powerset, tot U *
      ((if U ⊆ S then f S else 0) * (if U ⊆ T then g T else 0)) := by
  have hu : (S ∩ T).powerset ⊆ P.powerset :=
    powerset_mono.mpr (Subset.trans inter_subset_left hS)
  rw [← tot_sum,mul_sum]
  have he : ∑ U ∈ (S ∩ T).powerset, tot U *
      ((if U ⊆ S then f S else 0) * (if U ⊆ T then g T else 0)) =
      ∑ U ∈ P.powerset, tot U *
      ((if U ⊆ S then f S else 0) * (if U ⊆ T then g T else 0)) := by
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

theorem diagonal224 (P : Finset ℕ) (f g : Finset ℕ → ℝ) :
    ∑ S ∈ P.powerset, ∑ T ∈ P.powerset, f S * g T * val (S ∩ T) =
      ∑ U ∈ P.powerset, tot U * (above P f U * above P g U) := by
  simp only [above,sum_mul_sum]
  simp only [mul_sum]
  rw [← sum_product' P.powerset P.powerset (fun S T => f S * g T * val (S ∩ T))]
  have he : ∀ U, ∑ S ∈ P.powerset, ∑ T ∈ P.powerset, tot U *
      ((if U ⊆ S then f S else 0) * (if U ⊆ T then g T else 0)) =
      ∑ z ∈ P.powerset ×ˢ P.powerset, tot U *
      ((if U ⊆ z.1 then f z.1 else 0) * (if U ⊆ z.2 then g z.2 else 0)) :=
    fun _ => by rw [sum_product]
  simp_rw [he]
  rw [sum_comm (s:=P.powerset) (t:=P.powerset ×ˢ P.powerset)]
  apply sum_congr rfl
  intro z hz
  exact inter_value224 (mem_powerset.mp (mem_product.mp hz).1) _ _ _


end EHReflect.Short

namespace EHReflect.Arithmetic.Tensor224
open Short Finset
open CrossLane224 (kernel)

def feature (v : ℝ) (P : Finset ℕ) (F : ℝ→ℝ) (U : Finset ℕ) :=
  coeff U * raw v (P\U) F (part v (Short.val U))

theorem kernel_diag {P : Finset ℕ} (hP : Primes P) (v : ℝ) (F G : ℝ→ℝ) :
    kernel v P F G=∑ U∈P.powerset,tot U*feature v P F U*feature v P G U := by
  refine Eq.trans ?_ ((diagonal224 P (atom v F) (atom v G)).trans ?_)
  · apply sum_congr rfl
    intro S hS
    apply sum_congr rfl
    intro T _
    have hs : Primes S := fun p hp => hP p (mem_powerset.mp hS hp)
    rw [overlap hs T,atom,atom]
    ring
  · apply sum_congr rfl
    intro U hU
    rw [atom_sum hP (mem_powerset.mp hU),atom_sum hP (mem_powerset.mp hU),feature,feature]
    ring
    
#print axioms kernel_diag
end EHReflect.Arithmetic.Tensor224
