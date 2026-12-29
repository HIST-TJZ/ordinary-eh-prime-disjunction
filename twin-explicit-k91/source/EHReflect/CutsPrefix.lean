import EHReflect.CutsMove

/-! An inserted point does not move any old cut. The prefix sums use the original ordering. -/
noncomputable section
namespace EHReflect.Moments.Cuts
open Filter Topology MeasureTheory Set Finset


def pos : ℕ → Parts → ℝ
  | 0,t => t.getD 0 0
  | i+1,t => t.getD 0 0 + pos i t.tail

def after (i j : ℕ) := if j ≤ i then i+1 else i

variable {i j n : ℕ} {t : Parts}

theorem after_le (hi : i < n) (j : ℕ) : after i j ≤ n := by
  unfold after
  split <;> omega

theorem after_left (i j : ℕ) : after i j = seat i j true := by
  simp only [after,seat,and_true]
  split_ifs <;> omega

theorem after_right (i j : ℕ) : after i j + 1 = seat (i+1) j false := by
  simp only [after,seat,Bool.false_eq_true,and_false,or_false]
  split_ifs <;> omega

theorem pos_meas (i : ℕ) : Measurable (pos i) := by
  induction i with
  | zero => exact coord_meas 0
  | succ i ih => exact (coord_meas 0).add (ih.comp tail_meas)

theorem pos_next (i : ℕ) (t : Parts) :
    pos (i+1) t = pos i t + t.getD (i+1) 0 := by
  induction i generalizing t with
  | zero => cases t <;> simp [pos]
  | succ i ih =>
    change t.getD 0 0 + pos (i+1) t.tail = (t.getD 0 0 + pos i t.tail) + t.getD (i+1+1) 0
    rw [ih,← add_assoc]
    cases t <;> simp

theorem pos_mono (h : inBox t) : Monotone fun i => pos i t := by
  apply monotone_nat_of_le_succ
  intro n
  exact (pos_next n t).symm ▸ le_add_of_nonneg_right (h.coord (n+1)).1

theorem pos_fork (hi : i < t.length) (hj : j < t.length) (x : ℝ) :
    pos (after i j) (fork j x t) = pos i t := by
  induction i generalizing j t with
  | zero =>
    cases t with
    | nil => simp at hi
    | cons y l =>
      cases j <;> simp [after,pos]
  | succ i ih =>
    cases t with
    | nil => simp at hi
    | cons y l =>
      cases j with
      | zero =>
        simp only [after,Nat.zero_le,↓reduceIte,fork_zero,pos,List.getD_cons_zero,List.tail_cons]
        ring
      | succ j =>
        have hu : after (i+1) (j+1) = after i j + 1 := by
          simp only [after,Nat.succ_le_succ_iff]
          split <;> rfl
        rw [hu,fork_cons]
        change y + pos (after i j) (fork j x l) = y + pos i l
        rw [ih (j:=j) (t:=l) (by simpa using hi) (by simpa using hj)]

variable {w : ℝ → ℝ}

theorem weight_test (hw : Rise w) (i n : ℕ) : STest n (fun t => w (pos i t)) :=
  ⟨hw.meas.comp (pos_meas i),1,zero_le_one,fun _ _ _ => hw.abs _⟩

#print axioms pos_next
#print axioms pos_fork
#print axioms weight_test

end EHReflect.Moments.Cuts
