import EHReflect.FlipHead

/-! Remember the rank-three condition in the row weight. The opposing list is unchanged. -/
noncomputable section
namespace EHReflect.Resolution.Thin
open Short Finset Arithmetic Limit Filter

variable {β ι : Type*} {u : Ultrafilter ι} {R : ι → Row β Pair}
    {d b : ℝ} {r : Row β Pair} {k : ℕ}

def indicator3 (d : ℝ) (t : Parts) : ℝ :=
  if t.length = 3 ∧ d ≤ least t then 1 else 0

theorem indicator3_nn (d : ℝ) (t : Parts) : 0 ≤ indicator3 d t := by
  unfold indicator3
  split <;> norm_num

theorem indicator3_perm {s t : Parts} (h : s.Perm t) (d : ℝ) :
    indicator3 d s = indicator3 d t := by
  simp only [indicator3,h.length_eq,least_perm h]

def projectLast (w : Pair) : Pair := (⟨[],by simp [posList]⟩,w.2)

def scopedRow (d : ℝ) (r : Row β Pair) : Row β Pair where
  tab := r.tab
  w i := r.w i * indicator3 d (first (r.point i))
  point i := projectLast (r.point i)

theorem scoped_eval (r : Row β Pair) (d : ℝ) (f : Pair → ℝ) :
    (scopedRow d r).eval f = r.eval (fun w => indicator3 d (first w) * f (projectLast w)) := by
  simp only [Row.eval,scopedRow,mul_assoc]

theorem scoped_pos (hr : r.Pos) (d : ℝ) : (scopedRow d r).Pos :=
  fun _ hi => mul_nonneg (hr _ hi) (indicator3_nn _ _)

theorem scoped_unit (hr : unitRows u R last) (d : ℝ) :
    unitRows u (fun i => scopedRow d (R i)) last := by
  intro ε he
  filter_upwards [hr ε he] with i hi
  intro j hj hw
  exact hi j hj (left_ne_zero_of_mul hw)

theorem scoped_order (hr : Ordered r last first) (d : ℝ) :
    Ordered (scopedRow d r) last first := by
  intro n i hi f
  rw [scoped_eval,scoped_eval]
  have h := hr n i hi fun x y => indicator3 d y * f x []
  simpa only [mul_ite,mul_zero,show ∀ w, first (projectLast w) = [] from fun _ => rfl,
    show ∀ w, last (projectLast w) = last w from fun _ => rfl] using h

theorem scoped_marked (r : Row β Pair) (d : ℝ) (k : ℕ) (g : Parts → ℝ) (b : ℝ) :
    (scopedRow d r).eval (marked last first b k g) =
      r.eval (fun w => selectRank (k+1) g (indicator3 d) (last w) (first w)) := by
  rw [scoped_eval]
  apply congrArg r.eval
  funext w
  have hh : square b (first (projectLast w)) = 1 := by
    change square b [] = 1
    simp [square,Q,profile_unit]
  rw [marked,hh,mul_one,show last (projectLast w) = last w from rfl,selectRank,mul_ite,mul_zero]
  rw [mul_comm (indicator3 _ _)]

theorem scoped_count (D : Board) (s : Bool) (d b : ℝ) (k : ℕ) (g : Parts → ℝ) :
    (scopedRow d (D.front s)).eval (marked last first b k g) =
    (Mode.direct s).count D fun Y Z =>
      (prefixSum D.L k Z fun x T =>
        if T.Prime then part D.L T * g (part D.L T :: x) else 0) *
      indicator3 d (parts D.L Y) := by
  rw [scoped_marked]
  let G := selectRank (k+1) g (indicator3 d)
  have h := Mode.flatten (o:=.direct s) (by trivial) D (fun x y => G y x)
  refine h.trans ((Mode.direct s).count_congr _ ?_)
  intro Y Z _ hZ hL
  have he : average D.L Y Z (fun x y => G y x) = average D.L Z Y G :=
    mean_comm Y Z (fun t w => G (digits D.L w) (digits D.L t))
  rw [he,show G = selectRank (k+1) g (indicator3 d) from rfl,
    average_rank hL _ _ _ (fun _ _ h => indicator3_perm h d),ranked_prime hZ hL k g]

#print axioms indicator3_nn
#print axioms indicator3_perm
#print axioms scoped_eval
#print axioms scoped_pos
#print axioms scoped_unit
#print axioms scoped_order
#print axioms scoped_marked
#print axioms scoped_count

end EHReflect.Resolution.Thin
