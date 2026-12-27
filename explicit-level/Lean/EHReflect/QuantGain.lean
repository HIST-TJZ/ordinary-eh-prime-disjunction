import EHReflect.QuantTransition
import EHReflect.QuantHalf

/-! Numerical gain bound on the active interval and exact vanishing to
both sides. No choice of maxima of unspecified smooth functions is used. -/
noncomputable section
namespace EHReflect.Resolution
open Set Four

def gainPrice :=
  productPrice 2 2 (transitionPrice 2*2^2) + productPrice 2 2 (transitionPrice 2*1^2)

theorem gain_jet : Jet (Icc 0 2) 2 gainPrice gain := by
  have hi : Jet (Icc 0 2) 2 2 (fun x => x) := by
    have h := Jet.affine (c:=0) (Icc 0 2) 2 (by norm_num : |(1:ℝ)| ≤ 2)
      (fun x hx => by rw [one_mul,add_zero,abs_of_nonneg hx.1]; exact hx.2)
    simpa only [one_mul,add_zero] using h
  have h₁ := (transition 2).affine_global (by norm_num : (1:ℝ) ≤ 2)
    (by norm_num : |(2:ℝ)| ≤ 2) (-(1/2)) (Icc 0 2)
  have h₂ := (transition 2).affine_global (le_refl 1)
    (by norm_num : |(1:ℝ)| ≤ 1) (-(1/2)) (Icc 0 2)
  have h := (hi.mul h₁).sub (hi.mul h₂)
  convert h using 1
  funext x
  rw [gain,turn,turn,one_mul,← sub_eq_add_neg,← sub_eq_add_neg]
  ring

theorem global_bound {F : ℝ → ℝ} {n : ℕ} {B : ℝ} (h : Jet (Icc 0 2) n B F)
    (hl : ∀ x, x < 1/4 → F x = 0) (hr : ∀ x, 3/2 < x → F x = 0)
    (x : ℝ) : |F x| ≤ B := by
  rcases le_or_gt 0 x with hx|hx
  · rcases le_or_gt x 2 with he|he
    · exact h.bound x ⟨hx,he⟩
    rw [hr _ (by linarith),abs_zero]
    exact h.nn
  rw [hl _ (by linarith),abs_zero]
  exact h.nn

theorem gain_numeric : GainCost gainPrice := by
  have h := gain_jet
  have hl := zero_deriv_head gain_left
  have hr := zero_deriv_tail gain_right
  exact ⟨h.nn,fun x => ⟨global_bound h gain_left gain_right x,global_bound h.next.2 hl hr x,
    global_bound h.next.2.next.2 (zero_deriv_head hl) (zero_deriv_tail hr) x⟩⟩

#print axioms gain_numeric
end EHReflect.Resolution
