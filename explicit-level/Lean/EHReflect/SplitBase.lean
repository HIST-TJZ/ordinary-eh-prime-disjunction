import EHReflect.Words

/-! Splitting an arbitrary coordinate. All interval integrals are unnormalized. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter

theorem meas_set_interval {α : Type*} [MeasurableSpace α]
    {a b : α → ℝ} {f : α → ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun x => ∫ t in Ioc (a x) (b x), f x t) := by
  let S : Set (α × ℝ) := {p | p.2 ∈ Ioc (a p.1) (b p.1)}
  have hs : MeasurableSet S :=
    (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))
  have hm := ((hf.indicator hs).stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
  have he (x : α) : (∫ t, S.indicator (Function.uncurry f) (x,t)) =
      ∫ t in Ioc (a x) (b x), f x t := by
    change (∫ t, (Ioc (a x) (b x)).indicator (f x) t) = _
    exact integral_indicator measurableSet_Ioc
  simp_rw [← he]
  exact hm

theorem meas_interval {α : Type*} [MeasurableSpace α]
    {a b : α → ℝ} {f : α → ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun x => ∫ t in a x..b x, f x t) :=
  (meas_set_interval ha hb hf).sub (meas_set_interval hb ha hf)

theorem interval_bd {f : ℝ → ℝ} {a b C : ℝ} (hf : Measurable f)
    (hh : ∀ t ∈ Icc a b, |f t| ≤ C) (hab : a ≤ b) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  apply (integrable_const C).mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simpa [Real.norm_eq_abs] using hh t ht

theorem interval_bound {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hh : ∀ t ∈ Icc a b, |f t| ≤ C) : |∫ t in a..b, f t| ≤ C * (b-a) := by
  rw [← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=a) (b:=b) (f:=f) (C:=C) (by
      rw [uIoc_of_le hab]
      intro t ht
      simpa [Real.norm_eq_abs] using hh t ⟨ht.1.le,ht.2⟩)
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab),abs_sub_comm a b,mul_comm] using h

def fork : ℕ → ℝ → Parts → Parts
  | 0,x,l => x :: (l.getD 0 0 - x) :: l.tail
  | i+1,x,l => l.getD 0 0 :: fork i x l.tail

@[simp] theorem fork_zero (x y : ℝ) (l : Parts) : fork 0 x (y::l) = x::(y-x)::l := by
  simp [fork]

@[simp] theorem fork_cons (i : ℕ) (x y : ℝ) (l : Parts) :
    fork (i+1) x (y::l) = y :: fork i x l := by simp [fork]

@[fun_prop] theorem fork_meas {α : Type*} [MeasurableSpace α]
    {x : α → ℝ} {l : α → Parts} (i : ℕ) (hx : Measurable x) (hl : Measurable l) :
    Measurable (fun z => fork i (x z) (l z)) := by
  induction i generalizing l with
  | zero => exact mcons hx (mcons (((coord_meas 0).comp hl).sub hx) (tail_meas.comp hl))
  | succ i ih => exact mcons ((coord_meas 0).comp hl) (ih (tail_meas.comp hl))

theorem fork_box {l : Parts} {x : ℝ} {i : ℕ}
    (hi : i < l.length) (hl : inBox l) (hx : x ∈ Icc (0:ℝ) (l.getD i 0)) :
    (fork i x l).length = l.length+1 ∧ inBox (fork i x l) := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp at hi
    | cons y l =>
      obtain ⟨hy,ht⟩ := List.forall_mem_cons.mp hl
      simp only [List.getD_cons_zero] at hx
      rw [fork_zero]
      exact ⟨rfl,(inBox.cons (inBox.cons ht ⟨sub_nonneg.mpr hx.2,(sub_le_self y hx.1).trans hy.2⟩)
        ⟨hx.1,hx.2.trans hy.2⟩)⟩
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons y l =>
      obtain ⟨hy,ht⟩ := List.forall_mem_cons.mp hl
      simp only [List.getD_cons_succ] at hx
      obtain ⟨he,hb⟩ := ih (by simpa using hi : i < l.length) ht hx
      exact ⟨by simp [he],by rw [fork_cons]; exact hb.cons hy⟩

def branch (i : ℕ) (f : Parts → ℝ) (l : Parts) :=
  ∫ x in (0:ℝ)..l.getD i 0, f (fork i x l)

theorem branch_meas {f : Parts → ℝ} (hf : Measurable f) (i : ℕ) : Measurable (branch i f) :=
  meas_interval measurable_const (coord_meas i) (hf.comp (fork_meas i measurable_snd measurable_fst))

theorem STest.branch_test {f : Parts → ℝ} {n i : ℕ} (hf : STest (n+1) f) (hi : i < n) :
    STest n (branch i f) := by
  obtain ⟨B,hB,h⟩ := hf.bd
  refine ⟨branch_meas hf.meas _,B,hB,?_⟩
  intro l hl hb
  apply (interval_bound (hb.coord i).1 ?_).trans
    (show B * (l.getD i 0 - 0) ≤ B by rw [sub_zero]; exact mul_le_of_le_one_right hB (hb.coord i).2)
  intro x hx
  obtain ⟨he,ht⟩ := fork_box (hi.trans_eq hl.symm) hb hx
  exact h _ (by omega) ht

@[simp] theorem branch_cons (i : ℕ) (f : Parts → ℝ) (x : ℝ) (l : Parts) :
    branch (i+1) f (x::l) = branch i (fun b => f (x::b)) l := by
  simp only [branch,List.getD_cons_succ,fork_cons]

@[simp] theorem branch_zero (f : Parts → ℝ) (x : ℝ) (l : Parts) :
    branch 0 f (x::l) = ∫ u in (0:ℝ)..x, f (u::(x-u)::l) := by
  simp only [branch,List.getD_cons_zero,fork_zero]

#print axioms STest.branch_test
end EHReflect
