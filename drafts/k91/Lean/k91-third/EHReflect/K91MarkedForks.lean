import EHReflect.Almost
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter
set_option maxHeartbeats 0

theorem fork_disjoint91 (i j : ℕ) (hij : i<j) (x y : ℝ) (l : Parts)
    (hj : j<l.length) :
    fork (j+1) y (fork i x l)=fork i x (fork j y l) := by
  induction i generalizing j l with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      cases l with
      | nil => simp at hj
      | cons z l => simp [fork]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases l with
      | nil => simp at hj
      | cons z l =>
        simp only [fork_cons]
        rw [ih j (by omega) l (by simp at hj;omega)]

theorem fork_coord_before91 (i j : ℕ) (hij : i<j) (x : ℝ) (l : Parts)
    (hj : j<l.length) :
    (fork j x l).getD i 0=l.getD i 0 := by
  induction i generalizing j l with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      cases l with
      | nil => simp at hj
      | cons z l => simp [fork]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases l with
      | nil => simp at hj
      | cons z l =>
        simp only [fork,List.getD_cons_succ]
        exact ih j (by omega) l (by simp at hj;omega)

theorem fork_coord_after91 (i j : ℕ) (hij : i<j) (x : ℝ) (l : Parts)
    (hj : j<l.length) :
    (fork i x l).getD (j+1) 0=l.getD j 0 := by
  induction i generalizing j l with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      cases l with
      | nil => simp at hj
      | cons z l => simp [fork]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases l with
      | nil => simp at hj
      | cons z l =>
        simp only [fork,List.getD_cons_succ]
        exact ih j (by omega) l (by simp at hj;omega)

theorem fork_coord_self91 (i : ℕ) (x : ℝ) (l : Parts) (hi : i<l.length) :
    (fork i x l).getD i 0=x := by
  induction i generalizing l with
  | zero => simp [fork]
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons z l => simp only [fork,List.getD_cons_succ]; exact ih l (by simp at hi;omega)

#print axioms fork_disjoint91
#print axioms fork_coord_after91
end EHReflect.K91Mixed
