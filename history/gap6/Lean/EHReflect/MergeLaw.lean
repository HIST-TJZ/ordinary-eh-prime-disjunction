import EHReflect.OrderedColumn

/-! Pushing a density through a merge of two consecutive log factors.
The prefix test is evaluated using 1 minus the prefix sum so that it is
independent of the progression variable on the finite arithmetic rows. -/
noncomputable section
namespace EHReflect.Limit
open MeasureTheory Filter Topology Set Moments

def fuse (t : Parts) := (t.getD 0 0 + t.getD 1 0) :: t.tail.tail
def anchor (t : Parts) := (1-t.tail.sum) :: t.tail

@[simp] theorem fuse_cons (x y : ℝ) (t : Parts) : fuse (x::y::t) = (x+y)::t := by
  simp [fuse]
@[simp] theorem anchor_cons (x : ℝ) (t : Parts) : anchor (x::t) = (1-t.sum)::t := rfl

@[fun_prop] theorem fuse_cont : Continuous fuse :=
  List.continuous_cons.comp (((parts_coord 0).add (parts_coord 1)).prodMk
    (tail_cont.comp tail_cont))
@[fun_prop] theorem anchor_cont : Continuous anchor :=
  List.continuous_cons.comp ((continuous_const.sub (List.continuous_sum.comp tail_cont)).prodMk tail_cont)
@[fun_prop] theorem firstVal_cont : Continuous firstVal := parts_coord 0

theorem fuse_sum {t : Parts} (h : 2 ≤ t.length) : (fuse t).sum = t.sum := by
  rcases t with _|⟨a,_|⟨b,t⟩⟩
  · simp at h
  · simp at h
  · simp [add_assoc]

theorem anchor_simplex (n : ℕ) : ∀ᵐ t ∂simplex n 1, anchor t = t := by
  filter_upwards [simplex_ae n 1] with t ht
  cases t with
  | nil => simp at ht
  | cons x t =>
    have h := ht.2.2
    rw [List.sum_cons] at h
    rw [anchor_cons,show 1-t.sum=x by linarith]

variable {n : ℕ} {d f : Parts → ℝ}

theorem fuse_branch (hd : STest (n+2) d) (hf : Continuous f) :
    (∫ t, d t * f (fuse t) ∂simplex (n+1) 1) =
    ∫ t, branch 0 d t * f t ∂simplex n 1 := by
  have he := (hd.mul (continuous_STest (hf.comp fuse_cont) _)).branch_first zero_le_one le_rfl
  refine he.symm.trans ?_
  apply integral_congr_ae
  filter_upwards [simplex_ae n 1] with t ht
  cases t with
  | nil => simp at ht
  | cons x t =>
    simp only [branch_zero,Function.comp_apply,fuse_cons,add_sub_cancel,
      add_sub_cancel_left,add_sub_cancel_right,← intervalIntegral.integral_mul_const]

theorem fuse_twice (hd : STest (n+3) d) (hf : Continuous f) :
    (∫ t, d t * f (fuse (fuse t)) ∂simplex (n+2) 1) =
    ∫ t, branch 0 (branch 0 d) t * f t ∂simplex n 1 :=
  (fuse_branch (n:=n+1) hd (hf.comp fuse_cont)).trans
    (fuse_branch (hd.branch_test (by omega)) hf)

theorem anchor_int (n : ℕ) (d f : Parts → ℝ) :
    (∫ t, d t * f (anchor t) ∂simplex n 1) = ∫ t, d t * f t ∂simplex n 1 := by
  apply integral_congr_ae
  filter_upwards [anchor_simplex n] with t ht
  simp only [ht]

theorem anchor_le {t : Parts} {δ B : ℝ} (ht : 1 ≤ t.length) (hs : |t.sum-1| ≤ δ)
    (hb : firstVal t ≤ B) : firstVal (anchor t) ≤ B+δ := by
  cases t with
  | nil => simp at ht
  | cons x t =>
    simp only [anchor_cons,firstVal,List.getD_cons_zero,List.sum_cons] at hs hb ⊢
    linarith [(abs_le.mp hs).1]

#print axioms fuse_twice
#print axioms anchor_int
end EHReflect.Limit
