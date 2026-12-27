import EHReflect.Collision

/-! Absolute estimates are stable under products with disjointness
imposed afterwards. -/
noncomputable section
namespace EHReflect.Arithmetic.Pack
open Short Finset Classical

variable {α β : Type*} {X j : ℕ} {B C : ℝ} {P : Pack α} {Q : Pack β}

def combine (X : ℕ) (B C : ℝ) := B*C*(2+logOne X)

theorem combine_slow {f g : Scale} (hf : Slow f) (hg : Slow g) :
    Slow (fun X => combine X (f X) (g X)) :=
  (hf.mul hg).mul ((Slow.constant 2).plus Slow.log)

theorem cross_bound {I : Finset α} {J : Finset β} {f : α → ℝ} {g : β → ℝ}
    (hf : ∀ i ∈ I, 0 ≤ f i) (hg : ∀ l ∈ J, 0 ≤ g l)
    (ha : ∑ i ∈ I, f i ≤ B) (hb : ∑ l ∈ J, g l ≤ C) :
    ∑ z ∈ I ×ˢ J, f z.1 * g z.2 ≤ B*C := by
  rw [sum_product,← sum_mul_sum]
  exact mul_le_mul ha hb (sum_nonneg hg) ((sum_nonneg hf).trans ha)

theorem Bound.times (h : P.Bound X B) (v : P.Valid X j) (g : Q.Bound X C) :
    (P.times Q).Bound X (combine X B C) := by
  have hn := h.nonneg
  have gn := g.nonneg
  have hl := logOne_pos X
  have hb : 2*(B*C) ≤ combine X B C := by
    rw [combine,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hl.le) (by positivity)
  constructor
  · intro z hz
    exact mul_nonneg (h.nn _ (mem_product.mp hz).1) (g.nn _ (mem_product.mp hz).2)
  · exact (cross_bound h.nn g.nn h.mass g.mass).trans ((by nlinarith : B*C ≤ 2*(B*C)).trans hb)
  · intro p hp
    have h₁ := cross_bound (fun i hi => show 0 ≤ if p ∈ P.supp i then P.wt i else 0 by
      split; exacts [h.nn _ hi,le_rfl]) g.nn (h.touch p hp) g.mass
    have h₂ := cross_bound h.nn (fun l hl => show 0 ≤ if p ∈ Q.supp l then Q.wt l else 0 by
      split; exacts [g.nn _ hl,le_rfl]) h.mass (g.touch p hp)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 1/(p:ℝ)))
    refine le_trans ?_ ((add_le_add h₁ h₂).trans (le_of_eq (by ring)))
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro z hz
    have hc := mul_nonneg (h.nn _ (mem_product.mp hz).1) (g.nn _ (mem_product.mp hz).2)
    simp only [Pack.times,mem_union]
    split_ifs <;> first | linarith only [hc] | tauto
  · have h₁ := cross_bound (fun i hi => show 0 ≤ if P.ok i then 0 else P.wt i by
      split; exacts [le_rfl,h.nn _ hi]) g.nn h.bad g.mass
    have h₂ := cross_bound h.nn (fun l hl => show 0 ≤ if Q.ok l then 0 else Q.wt l by
      split; exacts [le_rfl,g.nn _ hl]) h.mass g.bad
    have h₃ := h.collision v g
    refine le_trans ?_ ((add_le_add (add_le_add h₁ h₂) h₃).trans (le_of_eq (by unfold combine; ring)))
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro z hz
    have hc := mul_nonneg (h.nn _ (mem_product.mp hz).1) (g.nn _ (mem_product.mp hz).2)
    simp only [Pack.times]
    split_ifs <;> first | linarith only [hc] | tauto

#print axioms Bound.times
end EHReflect.Arithmetic.Pack
