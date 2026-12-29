import EHReflect.AllDensity

/-! Restrict only where a macroscopic residual coordinate is guaranteed.
Once the rank is fixed and the scale small, the cutoff disappears exactly. -/
noncomputable section
namespace EHReflect.Limit
open MeasureTheory Filter Set Topology Moments Four

def cap (δ : ℝ) (l : Parts) := max 0 (min 1 ((greatest l-12*δ)/(8*δ)))

theorem cap_cont (δ : ℝ) : Continuous (cap δ) :=
  continuous_const.max (continuous_const.min ((greatest_cont.sub continuous_const).div_const _))

theorem cap_nonneg (δ : ℝ) (l : Parts) : 0 ≤ cap δ l := le_max_left _ _
theorem cap_le (δ : ℝ) (l : Parts) : cap δ l ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem cap_zero {δ : ℝ} (hδ : 0 < δ) {l : Parts} (h : greatest l ≤ 12*δ) :
    cap δ l = 0 :=
  max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity)))

theorem cap_eq {δ : ℝ} (hδ : 0 < δ) {l : Parts} (h : 20*δ ≤ greatest l) :
    cap δ l = 1 := by
  rw [cap,min_eq_left ((le_div_iff₀ (by positivity)).mpr (by linarith)), max_eq_right zero_le_one]

theorem sum_max {l : Parts} {t : ℝ} (h : ∀ x ∈ l, x ≤ t) : l.sum ≤ l.length * t := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.length_cons,List.sum_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact add_le_add (ih h.2) h.1

theorem cap_full {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hd : 50*δ*rankFactor n ≤ 1)
    {l : Parts} (hl : l.length = n+1) (hs : 1/2 ≤ l.sum) : cap δ l = 1 := by
  apply cap_eq hδ
  by_contra! hh
  have he := sum_max ((greatest_le (show 0 ≤ 20*δ by positivity)).mp hh.le)
  rw [hl,Nat.cast_add,Nat.cast_one] at he
  unfold rankFactor at hd
  nlinarith

variable {ι β : Type*} {r : Row β Pair} {a c : Pair → Parts} {b δ : ℝ}

def column (a c : Pair → Parts) (b δ : ℝ) (n : ℕ) (r : Row β Pair) : Row β Parts where
  tab := r.tab
  w := fun j => r.w j * marked a c b n (cap δ) (r.point j)
  point := fun j => a (r.point j)

theorem column_pos (hr : r.Pos) (ha : Facing a c) (b δ : ℝ) (n : ℕ) :
    (column a c b δ n r).Pos :=
  fun j hj => mul_nonneg (hr j hj) (marked_nn ha b n (fun l _ => cap_nonneg δ l) _)

theorem column_len {n : ℕ} {j : β} (hw : (column a c b δ n r).w j ≠ 0) :
    (a (r.point j)).length = n+1 := by
  by_contra hh
  exact hw (by simp [column,marked,hh])

theorem column_eval (r : Row β Pair) (a c : Pair → Parts) (b δ : ℝ)
    (n : ℕ) (f : Parts → ℝ) : (column a c b δ n r).eval f =
    r.eval (marked a c b n (fun l => cap δ l * f l)) := by
  apply Finset.sum_congr rfl
  intro j _
  simp only [column,marked]
  split <;> ring

theorem column_full (ha : Holds r (fun w => |(a w).sum-1| ≤ 1/2)) {n : ℕ}
    (hδ : 0 < δ) (hd : 50*δ*rankFactor n ≤ 1) (f : Parts → ℝ) :
    (column a c b δ n r).eval f = r.eval (marked a c b n f) := by
  rw [column_eval]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hw : r.w j = 0
  · rw [hw,zero_mul,zero_mul]
  have hs : 1/2 ≤ (a (r.point j)).sum := by linarith [(abs_le.mp (ha j hj hw)).1]
  unfold marked
  split
  · next hl => simp only [cap_full hδ hd hl hs,one_mul]
  · rfl

theorem column_box (hh : Holds r (fun w => |(a w).sum-1| ≤ 1)) (ha : Facing a c)
    (b δ : ℝ) (n : ℕ) : Holds (column a c b δ n r) (· ∈ wordBox (n+1) 0 2) := by
  intro j hj hw
  have ht : r.w j ≠ 0 := fun h => hw (by simp [column,h])
  have hs : (a (r.point j)).sum ≤ 2 := by linarith [(abs_le.mp (hh j hj ht)).2]
  have hp := (ha (r.point j)).1
  exact ⟨(column_len hw).le,fun x hx =>
    ⟨(hp x hx).le,(List.single_le_sum (fun y hy => (hp y hy).le) x hx).trans hs⟩⟩

#print axioms column_full
#print axioms column_box
end EHReflect.Limit
