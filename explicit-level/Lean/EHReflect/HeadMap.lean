import EHReflect.MergeLaw

/-! Up to three residual factors can be bundled. A large marked
residual forces the auxiliary cutoff to be identically one. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set Moments

structure HeadMap (m : ℕ) (s : Parts → Parts) : Prop where
  cont : Continuous s
  support : ∀ t, t.length = m+1 → 1 ≤ (s t).length ∧
    (s t).sum = t.sum ∧ firstVal (s t) ≤ 3*greatest t

theorem coord_max (t : Parts) (i : ℕ) : t.getD i 0 ≤ greatest t := by
  by_cases h : i < t.length
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
    exact (greatest_le (greatest_nn t)).mp le_rfl _ (List.getElem_mem h)
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (le_of_not_gt h)]
  exact greatest_nn t

theorem head_one (n : ℕ) : HeadMap n id := by
  refine ⟨continuous_id,fun t ht => ⟨by simp [ht],rfl,?_⟩⟩
  change t.getD 0 0 ≤ 3 * greatest t
  linarith [greatest_nn t,coord_max t 0]

theorem head_two (n : ℕ) : HeadMap (n+1) fuse := by
  refine ⟨fuse_cont,fun t ht => ⟨by simp [fuse],fuse_sum (by omega),?_⟩⟩
  simp only [firstVal,fuse,List.getD_cons_zero]
  linarith [greatest_nn t,coord_max t 0,coord_max t 1]

theorem head_three (n : ℕ) : HeadMap (n+2) (fuse ∘ fuse) := by
  refine ⟨fuse_cont.comp fuse_cont,fun t ht => ?_⟩
  rcases t with _|⟨x,_|⟨y,_|⟨z,t⟩⟩⟩
  · simp at ht
  · simp at ht
  · simp at ht
  have h := (greatest_le (greatest_nn (x::y::z::t))).mp le_rfl
  refine ⟨by simp, by simp [add_assoc],?_⟩
  simp only [Function.comp_apply,fuse_cons,firstVal,List.getD_cons_zero]
  linarith [h x (by simp),h y (by simp),h z (by simp)]

def Lift (s : Parts → Parts) (g f : Parts → ℝ) (t : Parts) :=
  g (s t) * f (anchor (s t))

def Large (δ : ℝ) (f : Parts → ℝ) := ∀ t, firstVal t ≤ 200*δ → f t = 0

variable {m : ℕ} {s : Parts → Parts} {δ : ℝ} {g f : Parts → ℝ}

theorem HeadMap.cap (h : HeadMap m s) (hδ : 0 < δ) (hf : Large δ f)
    (g : Parts → ℝ) {t : Parts} (ht : t.length = m+1) (hs : |t.sum-1| ≤ δ) :
    cap δ t * Lift s g f t = Lift s g f t := by
  by_cases hm : 20*δ ≤ greatest t
  · rw [cap_eq hδ hm,one_mul]
  obtain ⟨hl,he,hmax⟩ := h.support t ht
  have h₀ := anchor_le hl (by rw [he]; exact hs : |(s t).sum-1| ≤ δ) hmax
  rw [Lift,hf _ (by linarith),mul_zero,mul_zero]

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι → Row β Pair}
    {a c : Pair → Parts} {b C : ℝ} {d : Parts → ℝ}

theorem Family.head (h : Family u (samples R a c b δ) C d)
    (hs : unitRows u R a) (hδ : 0 < δ) (hmap : HeadMap m s)
    (hg : Continuous g) (hc : Continuous f) (hf : Large δ f) :
    Tendsto (fun i => (R i).eval (marked a c b m (Lift s g f))) u
      (𝓝 (∫ t, d t * Lift s g f t ∂simplex m 1)) := by
  have ht : Continuous (Lift s g f) :=
    (hg.comp hmap.cont).mul (hc.comp (anchor_cont.comp hmap.cont))
  apply (h.realizes m _ ht).congr'
  filter_upwards [hs δ hδ] with i hi
  unfold samples
  rw [column_eval]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hw : (R i).w j = 0
  · rw [hw,zero_mul,zero_mul]
  unfold marked
  split
  · next hl => simp only [hmap.cap hδ hf g hl (hi j hj hw)]
  · rfl

#print axioms Family.head
end EHReflect.Limit
