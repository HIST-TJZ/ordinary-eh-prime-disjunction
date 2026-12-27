import EHReflect.WordMass
import EHReflect.SplitBase

/-! The factorials make the merge operation a binomial sum with unit coefficients. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter Finset

theorem STest.fin_sum {α : Type*} {f : α → Parts → ℝ} {k : ℕ} (S : Finset α)
    (hf : ∀ i ∈ S, STest k (f i)) : STest k (fun l => ∑ i ∈ S, f i l) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using STest.const k 0
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self _ _)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

namespace Moments

def mergedPoly (l r : Word) (n : ℕ) (t : Parts) :=
  ∑ i ∈ range (n+1), mon (child l r n i) t

theorem merged_fork (l r : Word) (n : ℕ) (x : ℝ) (t : Parts) :
    mergedPoly l r n (fork l.length x t) = mon (reduced l r n) t := by
  induction l generalizing t with
  | nil =>
    simp only [mergedPoly,child,reduced,List.nil_append,List.length_nil,fork,mon_cons]
    rw [show mon (n::r) t = term n (t.getD 0 0) * mon r t.tail from rfl,
      show term n (t.getD 0 0) = term n (x+(t.getD 0 0 - x)) by ring_nf, term_add,sum_mul]
    apply sum_congr rfl
    intro i hi
    ring
  | cons j l ih =>
    rw [List.length_cons,fork]
    change (∑ i ∈ range (n+1), mon (j::child l r n i) (t.getD 0 0 :: fork l.length x t.tail)) =
      mon (j::reduced l r n) t
    simp only [mon_cons,← mul_sum]
    exact congrArg (term j (t.getD 0 0) * ·) (ih t.tail)

theorem mon_parent (l r : Word) (n : ℕ) (t : Parts) :
    mon (reduced l r n) t * t.getD l.length 0 = ((n:ℝ)+1) * mon (parent l r n) t := by
  induction l generalizing t with
  | nil =>
    simp only [reduced,List.nil_append,parent,List.length_nil,mon]
    linear_combination mon r t.tail * term_succ n (t.getD 0 0)
  | cons j l ih =>
    change term j (t.getD 0 0) * mon (reduced l r n) t.tail * t.getD (l.length+1) 0 =
      ((n:ℝ)+1) * (term j (t.getD 0 0) * mon (parent l r n) t.tail)
    rw [show t.getD (l.length+1) 0 = t.tail.getD l.length 0 by cases t <;> simp]
    linear_combination term j (t.getD 0 0) * ih t.tail

theorem par_len (l r : Word) (n : ℕ) :
    (parent l r n).length = l.length+r.length+1 := by simp [parent,Nat.add_assoc]

theorem red_len (l r : Word) (n : ℕ) :
    (reduced l r n).length = l.length+r.length+1 := by simp [reduced,Nat.add_assoc]

theorem kid_len (l r : Word) (n i : ℕ) :
    (child l r n i).length = l.length+r.length+2 := by simp [child,Nat.add_assoc]

theorem parent_test (l r : Word) (n : ℕ) :
    STest (l.length+r.length+1) (mon (parent l r n)) := by
  rw [← par_len l r n]; exact mon_test _

theorem reduced_test (l r : Word) (n : ℕ) :
    STest (l.length+r.length+1) (mon (reduced l r n)) := by
  rw [← red_len l r n]; exact mon_test _

theorem child_test (l r : Word) (n i : ℕ) :
    STest (l.length+r.length+2) (mon (child l r n i)) := by
  rw [← kid_len l r n i]; exact mon_test _

theorem merged_test (l r : Word) (n : ℕ) :
    STest (l.length+r.length+2) (mergedPoly l r n) :=
  STest.fin_sum _ fun i _ => child_test l r n i

theorem merged_branch (l r : Word) (n : ℕ) (f : Parts → ℝ) (t : Parts) :
    branch l.length (fun v => mergedPoly l r n v * f v) t =
      mon (reduced l r n) t * branch l.length f t := by
  simp only [branch,merged_fork,intervalIntegral.integral_const_mul]

#print axioms merged_fork
end Moments
end EHReflect
