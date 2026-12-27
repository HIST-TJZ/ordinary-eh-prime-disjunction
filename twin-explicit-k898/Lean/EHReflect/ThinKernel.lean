import EHReflect.KernelSquare

/-! Removing a prime from the square kernel costs at most its inverse Euler factor. -/
noncomputable section
namespace EHReflect.Resolution.Thin
open Short Finset

variable {P D : Finset ℕ} {p : ℕ}

def keep (D : Finset ℕ) := ∏ p ∈ D, (1-1/(p:ℝ))

theorem euler_lower (hp : p.Prime) : (1:ℝ)/2 ≤ 1-1/(p:ℝ) := by
  have ht : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) ht]

theorem keep_nn (hd : Primes D) : 0 ≤ keep D :=
  prod_nonneg fun p hp => (by norm_num : (0:ℝ) ≤ 1/2).trans (euler_lower (hd _ hp))

theorem square_insert (hP : Primes P) (hp : p.Prime) (he : p ∉ P)
    (v : ℝ) (F : ℝ → ℝ) :
    squareKernel v (insert p P) F = (1-1/(p:ℝ))*squareKernel v P F +
      (1/(p:ℝ))*squareKernel v P (fun x => F x - F (x+part v p)) := by
  rw [squareKernel,sum_powerset_insert he,← sum_add_distrib,squareKernel,squareKernel,
    mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro S hS
  rw [sum_powerset_insert he,sum_powerset_insert he,← sum_add_distrib,← sum_add_distrib,
    ← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro T hT
  have hs := mem_powerset.mp hS
  have ht := mem_powerset.mp hT
  have h₁ : p ∉ S := fun h => he (hs h)
  have h₂ : p ∉ T := fun h => he (ht h)
  have h₃ : p ∉ S ∪ T := fun h => he (union_subset hs ht h)
  have hx := val_pos (S:=S) fun _ h => hP _ (hs h)
  have hy := val_pos (S:=T) fun _ h => hP _ (ht h)
  simp only [insert_union,union_insert,insert_idem,
    card_insert_of_not_mem h₁,card_insert_of_not_mem h₂,pow_succ,
    show Short.val (insert p S) = p*Short.val S from prod_insert h₁,
    show Short.val (insert p T) = p*Short.val T from prod_insert h₂,
    show Short.val (insert p (S ∪ T)) = p*Short.val (S ∪ T) from prod_insert h₃,
    Nat.cast_mul,part_mul v hp.pos hx,part_mul v hp.pos hy,
    add_comm (part v p)]
  ring

theorem erase_square (hP : Primes P) (hD : D ⊆ P)
    (v : ℝ) (F : ℝ → ℝ) :
    keep D * squareKernel v (P \ D) F ≤ squareKernel v P F := by
  induction D using Finset.induction_on with
  | empty => simp [keep]
  | @insert p D he ih =>
    have hd := (insert_subset_iff.mp hD).2
    have hp := (insert_subset_iff.mp hD).1
    have hz : Primes (P \ insert p D) := fun _ h => hP _ (mem_sdiff.mp h).1
    have hn : p ∉ P \ insert p D := by simp
    have hv := square_insert hz (hP p hp) hn v F
    have ho : insert p (P \ insert p D) = P \ D := by
      ext q
      by_cases eq : q = p
      · simp [eq,hp,he]
      · simp [eq]
    rw [ho] at hv
    rw [keep,prod_insert he,mul_comm (1-1/(p:ℝ)),mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ 1/(p:ℝ))
        (square_nn hz v (fun x => F x - F (x+part v p))))).trans_eq hv.symm)
      (keep_nn (D:=D) fun _ h => hP _ (hd h))).trans (ih hd)

#print axioms euler_lower
#print axioms keep_nn
#print axioms square_insert
#print axioms erase_square

end EHReflect.Resolution.Thin
