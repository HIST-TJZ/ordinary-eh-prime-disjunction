import EHReflect.WindowSmall

/-! Relabel an ordered splitting after sending a specified coordinate to the front. -/
noncomputable section
namespace EHReflect.Moments.Cuts
open Filter Topology MeasureTheory Finset Set


def relocate (i j : ℕ) := if j = i then 0 else if j < i then j+1 else j

def seat (i j : ℕ) (r : Bool) :=
  if j < i ∨ (j=i ∧ r=true) then i+1 else i

variable {i j n : ℕ} {t : Parts}

theorem relocate_le (hi : i ≤ n) (hj : j ≤ n) : relocate i j ≤ n := by
  unfold relocate
  split_ifs <;> omega

theorem seat_le (hi : i ≤ n) (j : ℕ) (r : Bool) : seat i j r ≤ n+1 := by
  unfold seat
  split <;> omega

theorem sum_relocate (hi : i ≤ n) (f : ℕ → ℝ) :
    ∑ j ∈ range (n+1), f (relocate i j) = ∑ j ∈ range (n+1), f j := by
  refine sum_bij (fun j _ => relocate i j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (relocate_le hi (Nat.le_of_lt_succ (mem_range.mp hj))))
  · intro j₁ h₁ j₂ h₂ he
    simp only [relocate] at he
    split_ifs at he <;> omega
  · intro j hj
    rw [Finset.mem_range] at hj
    by_cases h : j = 0
    · exact ⟨i,mem_range.mpr (by omega),by simp [relocate,h]⟩
    by_cases h' : j ≤ i
    · exact ⟨j-1,mem_range.mpr (by omega),by simp only [relocate];split_ifs <;> omega⟩
    exact ⟨j,mem_range.mpr hj,by simp only [relocate];split_ifs <;> omega⟩

theorem moved_value (hi : i < t.length) (hj : j < t.length) :
    (bring i t).getD (relocate i j) 0 = t.getD j 0 := by
  induction i generalizing j t with
  | zero =>
    cases t with
    | nil => simp at hi
    | cons y l =>
      have h : relocate 0 j = j := by unfold relocate;split_ifs <;> omega
      rw [h,bring_first]
  | succ i ih =>
    cases t with
    | nil => simp at hi
    | cons y l =>
      cases j with
      | zero => rw [show relocate (i+1) 0 = 1 by simp [relocate],bring_next];rfl
      | succ j =>
        by_cases he : j = i
        · subst j
          simp [relocate]
        have he' : relocate (i+1) (j+1) = relocate i j+1 := by
          unfold relocate
          split_ifs <;> omega
        have hh := ih (j:=j) (t:=l) (by simpa using hi) (by simpa using hj)
        obtain ⟨k,hk⟩ : ∃ k, relocate i j = k+1 :=
          ⟨relocate i j-1,by unfold relocate;split_ifs <;> omega⟩
        rw [hk,bring,List.getD_cons_succ] at hh
        rw [he',hk,bring_next,List.getD_cons_succ,List.getD_cons_succ,List.getD_cons_succ]
        exact hh

theorem fork_length (hj : j < t.length) (x : ℝ) :
    (fork j x t).length = t.length + 1 := by
  have h := (fork_perm hj x).length_eq
  have h' := (bring_perm hj).length_eq
  rw [bring,List.length_cons] at h'
  simp only [List.length_cons] at h
  omega

theorem seat_value (hi : i < t.length) (hj : j < t.length) (x : ℝ) (r : Bool) :
    (fork j x t).getD (seat i j r) 0 =
    if j=i then (if r then t.getD i 0-x else x) else t.getD i 0 := by
  induction i generalizing j t with
  | zero =>
    cases t with
    | nil => simp at hi
    | cons y l =>
      cases j <;> cases r <;> simp [seat]
  | succ i ih =>
    cases t with
    | nil => simp at hi
    | cons y l =>
      cases j with
      | zero => simp [seat]
      | succ j =>
        have hh : seat (i+1) (j+1) r = seat i j r + 1 := by
          simp only [seat,Nat.succ_lt_succ_iff,Nat.succ.injEq]
          split <;> rfl
        rw [hh,fork_cons,List.getD_cons_succ]
        simpa using ih (j:=j) (t:=l) (by simpa using hi) (by simpa using hj)

#print axioms sum_relocate
#print axioms moved_value
#print axioms seat_value

end EHReflect.Moments.Cuts
