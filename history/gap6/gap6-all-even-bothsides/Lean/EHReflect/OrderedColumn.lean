import EHReflect.CapRows

/-! Exact reversal of the operation that marks the first part. -/
noncomputable section
namespace EHReflect.Limit
open MeasureTheory Filter Set Topology Four

theorem greatest_nn (l : Parts) : 0 ≤ greatest l := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih => exact ih.trans (le_max_right _ _)

theorem greatest_perm {l k : Parts} (h : l.Perm k) : greatest l = greatest k := by
  have he {l k : Parts} (h : l.Perm k) : greatest l ≤ greatest k := by
    rw [greatest_le (greatest_nn k)]
    intro x hx
    exact (greatest_le (greatest_nn k)).mp le_rfl _ (h.mem_iff.mp hx)
  exact le_antisymm (he h) (he h.symm)

theorem cap_perm (δ : ℝ) {l k : Parts} (h : l.Perm k) : cap δ l = cap δ k := by
  simp only [cap,greatest_perm h]

theorem back_perm {l : Parts} {i : ℕ} (h : i < l.length) : (back i l).Perm l := by
  cases l with
  | nil => simp at h
  | cons x l =>
    simp only [back,List.getD_cons_zero,List.tail_cons]
    exact List.perm_insertIdx _ _ (by simp only [List.length_cons] at h; omega)

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι → Row β Pair} {a c : Pair → Parts}

def Ordered (r : Row β Pair) (a c : Pair → Parts) : Prop :=
  ∀ n i : ℕ, i ≤ n → ∀ f : Parts → Parts → ℝ,
    r.eval (fun w => if (a w).length = n+1 then f (back i (a w)) (c w) else 0) =
    r.eval (fun w => if (a w).length = n+1 then f (a w) (c w) else 0)

def samples (R : ι → Row β Pair) (a c : Pair → Parts) (b δ : ℝ) :=
  fun n i => column a c b δ n (R i)

theorem invariant_ordered (h : ∀ᶠ j in (u : Filter ι), Ordered (R j) a c)
    (b δ : ℝ) (n : ℕ) : Invariant u (samples R a c b δ n) n := by
  intro i hi f _
  filter_upwards [h] with j hj
  unfold samples
  rw [column_eval,column_eval]
  let F := fun l t : Parts => ((n+1).factorial:ℝ) * l.prod * (cap δ l * f l) * square b t
  refine Eq.trans ?_ (hj n i hi F)
  congr 1
  funext w
  unfold marked
  split
  · next hl =>
      have he := back_perm (show i < (a w).length by omega)
      simp only [F,he.prod_eq,cap_perm δ he,Function.comp_apply]
  · rfl

theorem column_family {b δ C : ℝ} (hC : 0 ≤ C)
    (ha : Facing a c) (hp : ∀ᶠ i in (u : Filter ι), (R i).Pos)
    (hs : unitRows u R a) (ho : ∀ᶠ j in (u : Filter ι), Ordered (R j) a c)
    (hb : ∀ n, Limited u (samples R a c b δ n) n C) :
    ∃ d, Family u (samples R a c b δ) C d := by
  refine family_exists hC hb (fun n => hp.mono fun _ hi => column_pos hi ha _ _ _)
    (fun n => ⟨_,compact_box (n+1) 0 2,?_⟩) (invariant_ordered ho _ _)
  exact (hs 1 one_pos).mono fun _ hi => column_box hi ha _ _ _

theorem Limited.exact {n : ℕ} {b δ C : ℝ} (h : Limited u (samples R a c b δ n) n C)
    (hs : unitRows u R a) (hδ : 0 < δ) (hd : 50*δ*rankFactor n ≤ 1)
    (f : Parts → ℝ) (hf : Continuous f) (hp : ∀ t, 0 ≤ f t)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in (u : Filter ι), (R i).eval (marked a c b n f) ≤
      C * (∫ t, f t ∂simplex n 1) + ε := by
  filter_upwards [hs (1/2) (by norm_num),h f hf hp ε he] with i hi hh
  rw [← column_full hi hδ hd]
  exact hh

theorem Family.exact {n : ℕ} {b δ C : ℝ} {d : Parts → ℝ}
    (h : Family u (samples R a c b δ) C d)
    (hs : unitRows u R a) (hδ : 0 < δ) (hd : 50*δ*rankFactor n ≤ 1)
    (f : Parts → ℝ) (hf : Continuous f) :
    Tendsto (fun i => (R i).eval (marked a c b n f)) u (𝓝 (∫ l, d l*f l ∂simplex n 1)) := by
  refine (h.realizes n f hf).congr' ?_
  exact (hs (1/2) (by norm_num)).mono fun _ hi => column_full hi hδ hd f

#print axioms column_family
#print axioms Family.exact
end EHReflect.Limit
