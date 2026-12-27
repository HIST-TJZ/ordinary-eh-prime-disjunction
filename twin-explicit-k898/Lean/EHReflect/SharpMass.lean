import EHReflect.BalanceConclusion

/-! Retain the diagonal totient factor. It compensates exactly for deletion of the marked primes. -/
noncomputable section
namespace EHReflect.Resolution.Sharp
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

variable {X p : ℕ} {P U : Finset ℕ}

theorem multiples (hP : Primes P) (hp : p.Prime) (he : p ∉ P) (X : ℕ) :
    (∑ m ∈ (avoid X P).filter (fun m => p ∣ m), 1/(m:ℝ)) ≤ mass X P / p := by
  let T := (avoid X P).filter fun n => p*n ≤ X
  have h : ∑ n ∈ T, 1/(n:ℝ)/p =
      ∑ m ∈ (avoid X P).filter (fun m => p ∣ m), 1/(m:ℝ) := by
    refine sum_bij' (fun n _ => p*n) (fun m _ => m/p) ?_ ?_
      (fun _ _ => Nat.mul_div_cancel_left _ hp.pos)
      (fun _ hm => Nat.mul_div_cancel' (mem_filter.mp hm).2) ?_
    · intro n hn
      exact mem_filter.mpr ⟨(scaled_avoid hP hp he).mpr (mem_filter.mp hn),dvd_mul_right _ _⟩
    · intro m hm
      dsimp only [T]
      rw [mem_filter,← scaled_avoid hP hp he,Nat.mul_div_cancel' (mem_filter.mp hm).2]
      exact (mem_filter.mp hm).1
    · intro n _
      rw [Nat.cast_mul]
      ring
  rw [← h,mass,Finset.sum_div]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

theorem insert_mass (hP : Primes P) (hp : p.Prime) (he : p ∉ P) (X : ℕ) :
    ((p:ℝ)-1)*mass X P ≤ p*mass X (insert p P) := by
  have hi : (avoid X P).filter (fun n => ¬ p ∣ n) = avoid X (insert p P) := by
    ext n
    simp only [mem_filter,avoid_mem,mem_insert]
    aesop
  have ht := sum_filter_add_sum_filter_not (avoid X P) (fun m => p ∣ m) (fun m => 1/(m:ℝ))
  rw [hi] at ht
  have hv : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hh := (le_div_iff₀ hv).mp (multiples hP hp he X)
  unfold mass at hh ⊢
  linarith only [hh,congrArg (fun x : ℝ => x*(p:ℝ)) ht]

theorem compensate (hP : Primes P) (hU : Primes U) (hd : Disjoint P U) (X : ℕ) :
    tot U * mass X P ≤ (val U:ℝ)*mass X (P ∪ U) := by
  induction U using Finset.induction_on with
  | empty => simp [tot,Short.val]
  | @insert p U hp ih =>
    have hp' := hU p (mem_insert_self _ _)
    have hu : Primes U := fun a ha => hU _ (mem_insert_of_mem ha)
    have hpd : p ∉ P := fun h => disjoint_left.mp hd h (mem_insert_self _ _)
    have hd' : Disjoint P U := disjoint_left.mpr fun _ h h' =>
      disjoint_left.mp hd h (mem_insert_of_mem h')
    have he := insert_mass (P:=P ∪ U) (fun a ha =>
      (mem_union.mp ha).elim (hP a) (hu a)) hp' (fun h => (mem_union.mp h).elim hpd hp) X
    have ht : 0 ≤ (p:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hp'.pos)
    have hh := mul_le_mul_of_nonneg_left (ih hu hd') ht
    have hi := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) (val U))
    rw [show P ∪ insert p U = insert p (P ∪ U) by ext; simp]
    rw [show tot (insert p U) = ((p:ℝ)-1)*tot U from prod_insert hp,
      show Short.val (insert p U) = p*Short.val U from prod_insert hp,Nat.cast_mul]
    linarith only [hh,hi]

theorem remove_mass (hP : Primes P) (hu : U ⊆ P) (X : ℕ) :
    tot U * mass X (P \ U) ≤ (val U:ℝ)*mass X P := by
  have h := compensate (P:=P \ U) (U:=U) (fun a ha => hP _ (mem_sdiff.mp ha).1)
    (fun a ha => hP _ (hu ha)) sdiff_disjoint X
  rwa [sdiff_union_of_subset hu] at h

#print axioms multiples
#print axioms insert_mass
#print axioms compensate
#print axioms remove_mass
end EHReflect.Resolution.Sharp
