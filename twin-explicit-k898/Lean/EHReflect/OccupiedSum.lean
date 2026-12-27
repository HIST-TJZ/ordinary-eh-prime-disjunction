import EHReflect.GridRank

/-! Only count vectors with no empty bin contribute to a finite difference. -/
noncomputable section
namespace EHReflect.Resolution.Occupied
open Finset Moments Grid Geo Limit Filter Set MeasureTheory

variable {u w : Word} {D n : ℕ} {t : Parts}

def full (n D : ℕ) := (counts n D).filter (fun w => 0 ∉ w)
def chance (n D : ℕ) (t : Parts) := ∑ w ∈ full n D, basis D w t

theorem full_mem : w ∈ full n D ↔ w.length = n ∧ w.sum = D ∧ 0 ∉ w := by
  rw [full,mem_filter,Grid.mem,and_assoc]

theorem chance_nn (hb : inBox t) (n D : ℕ) : 0 ≤ chance n D t :=
  sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (mon_bounds w hb).1

theorem chance_le (hb : inBox t) (hs : t.sum = 1) (hl : t.length=n) (D : ℕ) :
    chance n D t ≤ 1 := by
  subst n
  refine le_trans ?_ (basis_sum D hs).le
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun w _ _ => mul_nonneg (Nat.cast_nonneg _) (mon_bounds w hb).1)

theorem chance_test (n D : ℕ) : STest n (chance n D) := by
  have h : ∀ s : Finset Word, s ⊆ full n D → STest n (fun t => ∑ w ∈ s, basis D w t) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _;simp only [sum_empty];exact STest.const _ _
    | @insert w s he ih =>
      intro hh
      obtain ⟨hw,hs⟩ := insert_subset_iff.mp hh
      have ht : STest n (mon w) := by rw [← (full_mem.mp hw).1]; exact mon_test w
      simp only [sum_insert he]
      exact ((STest.const _ (D.factorial:ℝ)).mul ht).add (ih hs)
  exact h _ (Finset.Subset.refl _)

theorem payment (D : ℕ) (F : ℕ → ℝ) (ht : t.sum=1) (hb : inBox t) :
    (Q (curve D F) t)^2 ≤
      (∑ w ∈ counts t.length D, basis D w t * (fd w F)^2) * chance t.length D t := by
  have he := evaluate D F t
  rw [ht] at he
  have hv : Q (curve D F) t =
      ∑ w ∈ full t.length D, basis D w t * fd w F := by
    refine he.trans (sum_subset (filter_subset _ _) ?_).symm
    intro w hw hn
    have hz : 0 ∈ w := by_contra fun h => hn (mem_filter.mpr ⟨hw,h⟩)
    rw [fd_null w F hz,mul_zero]
  rw [hv]
  have h₀ (w : Word) : 0 ≤ basis D w t :=
    mul_nonneg (Nat.cast_nonneg _) (mon_bounds w hb).1
  have h₁ (w : Word) : 0 ≤ basis D w t * (fd w F)^2 :=
    mul_nonneg (h₀ w) (sq_nonneg _)
  refine le_trans (sum_sq_le_sum_mul_sum_of_sq_eq_mul (full t.length D)
    (fun w _ => h₁ w) (fun w _ => h₀ w)
      (fun w _ => by ring : ∀ w ∈ full t.length D,
        (basis D w t * fd w F)^2 = basis D w t * (fd w F)^2 * basis D w t)) ?_
  exact mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun w _ _ => h₁ w))
    (chance_nn hb _ _)

#print axioms full_mem
#print axioms chance_nn
#print axioms chance_le
#print axioms chance_test
#print axioms payment

end EHReflect.Resolution.Occupied
