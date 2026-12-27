import EHReflect.ListContinuous
import EHReflect.SimplexAE

/-! A countable family of moves acting transitively on the orderings
of every word. The inverse is only needed on the proper length stratum. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set

def back (i : ℕ) (l : Parts) : Parts := l.tail.insertIdx i (l.getD 0 0)
def move (i : ℕ) (l : Parts) := if i < l.length then bring i l else l
def walk : List ℕ → Parts → Parts
  | [],l => l
  | i::is,l => walk is (move i l)

theorem tail_cont : Continuous (List.tail : Parts → Parts) := by
  have he : (List.tail : Parts → Parts) = fun l => l.eraseIdx 0 := by
    funext l
    cases l <;> rfl
  rw [he]
  exact List.continuous_eraseIdx

theorem back_cont (i : ℕ) : Continuous (back i) :=
  List.continuous_insertIdx.comp ((parts_coord 0).prodMk tail_cont)

theorem back_bring {i : ℕ} {l : Parts} (hi : i < l.length) : back i (bring i l) = l := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp at hi
    | cons x l => rw [bring_first]; rfl
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons x l =>
      have hh := ih (show i < l.length by simpa using hi)
      simp only [back,bring,List.tail_cons,List.getD_cons_zero] at hh
      simp only [back,bring_next,List.tail_cons,List.getD_cons_zero,List.insertIdx_succ_cons,hh]

theorem move_meas (i : ℕ) : Measurable (move i) :=
  Measurable.ite (measurableSet_lt measurable_const length_meas) (bring_meas i) measurable_id

theorem walk_meas (s : List ℕ) : Measurable (walk s) := by
  induction s with
  | nil => exact measurable_id
  | cons i s ih => exact ih.comp (move_meas i)

theorem move_perm (i : ℕ) (l : Parts) : (move i l).Perm l := by
  unfold move
  split
  · exact bring_perm (by assumption)
  · exact List.Perm.refl _

theorem walk_perm (s : List ℕ) (l : Parts) : (walk s l).Perm l := by
  induction s generalizing l with
  | nil => exact List.Perm.refl _
  | cons i s ih => exact (ih _).trans (move_perm _ _)

theorem walk_append (s t : List ℕ) (l : Parts) : walk (s++t) l = walk t (walk s l) := by
  induction s generalizing l with
  | nil => rfl
  | cons i s ih => exact ih _

theorem lift_cons (x : ℝ) (l : Parts) (s : List ℕ) :
    ∃ t, walk t (x::l) = x::walk s l := by
  induction s generalizing l with
  | nil => exact ⟨[],rfl⟩
  | cons i s ih =>
    obtain ⟨t,ht⟩ := ih (move i l)
    by_cases h : i < l.length
    · refine ⟨(i+1)::1::t,?_⟩
      have he : move 1 (move (i+1) (x::l)) = x :: move i l := by
        simp [move,bring_next,h,bring,skipAt]
      rw [walk,walk,he,ht,walk]
    · rw [move,if_neg h] at ht
      exact ⟨t,by rw [walk,move,if_neg h]; exact ht⟩

theorem walk_transitive {l k : Parts} (h : l.Perm k) : ∃ s, walk s l = k := by
  induction h with
  | nil => exact ⟨[],rfl⟩
  | cons x h ih =>
    obtain ⟨s,rfl⟩ := ih
    exact lift_cons _ _ s
  | swap x y l => exact ⟨[1],by simp [walk,move,bring,skipAt]⟩
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨s,hs⟩ := ih₁
    obtain ⟨t,ht⟩ := ih₂
    exact ⟨s++t,by rw [walk_append,hs,ht]⟩

#print axioms walk_transitive
#print axioms back_bring
end EHReflect.Limit
