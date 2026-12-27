import EHReflect.MaskMertens224
import EHReflect.ThinRows

noncomputable section
namespace EHReflect.Resolution.Triangle224
open Short Finset Arithmetic Limit Filter Thin
open scoped Classical

def sliceIndicator (d a b : ℝ) (t : Parts) : ℝ :=
  if t.length=3 ∧ d≤least t ∧ ∃ x∈t,a≤x ∧ x≤b then 1 else 0

theorem slice_nn (d a b : ℝ) (t : Parts) : 0≤sliceIndicator d a b t := by unfold sliceIndicator; split <;> norm_num

theorem slice_perm {s t : Parts} (h : s.Perm t) (d a b : ℝ) :
    sliceIndicator d a b s=sliceIndicator d a b t := by
  unfold sliceIndicator
  simp only [h.length_eq,least_perm h,h.mem_iff]

def sliceRow {β : Type*} (d a b : ℝ) (r : Row β Pair) : Row β Pair where
  tab := r.tab
  w i := r.w i*sliceIndicator d a b (first (r.point i))
  point i := projectLast (r.point i)

theorem slice_eval {β : Type*} (r : Row β Pair) (d a b : ℝ) (f : Pair→ℝ) :
    (sliceRow d a b r).eval f = r.eval (fun w=>sliceIndicator d a b (first w)*f (projectLast w)) := by
  simp only [Row.eval,sliceRow,mul_assoc]

theorem slice_pos {β : Type*} {r : Row β Pair} (hr : r.Pos) (d a b : ℝ) :
    (sliceRow d a b r).Pos := fun _ hi=>mul_nonneg (hr _ hi) (slice_nn _ _ _ _)

theorem slice_unit {β ι : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair}
    (hr : unitRows u R last) (d a b : ℝ) : unitRows u (fun i=>sliceRow d a b (R i)) last := by
  intro ε he
  filter_upwards [hr ε he] with i hi
  intro j hj hw
  exact hi j hj (left_ne_zero_of_mul hw)

theorem slice_order {β : Type*} {r : Row β Pair} (hr : Ordered r last first) (d a b : ℝ) :
    Ordered (sliceRow d a b r) last first := by
  intro n i hi f
  rw [slice_eval,slice_eval]
  have h := hr n i hi fun x y=>sliceIndicator d a b y*f x []
  simpa only [mul_ite,mul_zero,show ∀ w,first (projectLast w)=[] from fun _=>rfl,
    show ∀ w,last (projectLast w)=last w from fun _=>rfl] using h

theorem slice_marked {β : Type*} (r : Row β Pair) (d a b : ℝ) (k : ℕ) (g : Parts→ℝ) (w : ℝ) :
    (sliceRow d a b r).eval (marked last first w k g) =
      r.eval (fun v=>selectRank (k+1) g (sliceIndicator d a b) (last v) (first v)) := by
  rw [slice_eval]
  apply congrArg r.eval
  funext v
  have hh : square w (first (projectLast v))=1 := by
    change square w []=1
    simp [square,Q,profile_unit]
  rw [marked,hh,mul_one,show last (projectLast v)=last v from rfl,selectRank,mul_ite,mul_zero]
  rw [mul_comm (sliceIndicator _ _ _ _)]

theorem slice_count (D : Board) (s : Bool) (d a b w : ℝ) (k : ℕ) (g : Parts→ℝ) :
    (sliceRow d a b (D.front s)).eval (marked last first w k g)=
      (Mode.direct s).count D fun Y Z =>
        (prefixSum D.L k Z fun x T=>if T.Prime then part D.L T*g (part D.L T::x) else 0)*
          sliceIndicator d a b (parts D.L Y) := by
  rw [slice_marked]
  let G := selectRank (k+1) g (sliceIndicator d a b)
  have h := Mode.flatten (o:=.direct s) (by trivial) D (fun x y=>G y x)
  refine h.trans ((Mode.direct s).count_congr _ ?_)
  intro Y Z _ hZ hL
  have he : average D.L Y Z (fun x y=>G y x)=average D.L Z Y G :=
    mean_comm Y Z (fun t w=>G (digits D.L w) (digits D.L t))
  rw [he,show G=selectRank (k+1) g (sliceIndicator d a b) from rfl,
    average_rank hL _ _ _ (fun _ _ h=>slice_perm h d a b),ranked_prime hZ hL k g]

#print axioms slice_count
end EHReflect.Resolution.Triangle224
