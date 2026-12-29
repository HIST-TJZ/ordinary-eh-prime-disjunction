import EHReflect.GridNear

/-! Track forward differences and their derivatives through a loss of j samples. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments Resolution Set

def cascade (d : ℕ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0,f => f
  | j+1,f => fun x => (↑(d-j):ℝ)*(cascade d j f (x+1/d)-cascade d j f x)

variable {f g : ℝ → ℝ} {d m j : ℕ} {B : ℝ}

theorem cascade_deriv (d j : ℕ) (hf : ∀ y, HasDerivAt f (g y) y) (x : ℝ) :
    HasDerivAt (cascade d j f) (cascade d j g x) x := by
  induction j generalizing x with
  | zero => exact hf x
  | succ j ih =>
    have ht := (ih (x+1/d)).comp x ((hasDerivAt_id' x).add_const (1/(d:ℝ)))
    rw [mul_one] at ht
    exact (ht.sub (ih x)).const_mul _

theorem derivative_jet (j n : ℕ) (hf : Jet (Icc 0 1) (j+n) B f) :
    Jet (Icc 0 1) n B (Leibniz.D j f) := by
  induction j generalizing f with
  | zero => simpa [Leibniz.D] using hf
  | succ j ih =>
    rw [← Leibniz.Dnext]
    rw [show j+1+n=j+n+1 by omega] at hf
    exact ih hf.next.2

theorem cascade_next (hj : m+1+j=d) (f : ℝ → ℝ) :
    sample d (cascade d (j+1) f) = changeBy (m+1) (sample d (cascade d j f)) := by
  funext i
  rw [sample,cascade,changeBy,sample,sample,show d-j=m+1 by omega,Nat.cast_succ i,add_div]

theorem cascade_step {x : ℝ} (hd : 0 < d) (hj : j ≤ d)
    (hf : ∀ y, HasDerivAt f (deriv f y) y) :
    ∃ z ∈ Ioo x (x+1/d), cascade d (j+1) f x =
      (1-(j:ℝ)/d)*cascade d j (deriv f) z := by
  obtain ⟨z,hz,he⟩ := slope_between (cascade_deriv d j hf)
    (show x < x+1/d by exact lt_add_of_pos_right x (by positivity))
  refine ⟨z,hz,?_⟩
  simp only [cascade,he,add_sub_cancel_left,Nat.cast_sub hj]
  field_simp

theorem partial_error {j B d u v z : ℝ} (hd : 0 < d) (hj : 0 ≤ j) (hj' : j ≤ d)
    (hb : 0 ≤ B) (h₁ : |u-v| ≤ j^2*B/d) (h₂ : |v-z| ≤ B/d) (h₃ : |z| ≤ B) :
    |(1-j/d)*u-z| ≤ (j+1)^2*B/d := by
  have hp := div_nonneg hj hd.le
  have hk := sub_nonneg.mpr ((div_le_one hd).mpr hj')
  have h : |u-z| ≤ j^2*B/d+B/d := (abs_sub_le _ v _).trans (add_le_add h₁ h₂)
  rw [show (1-j/d)*u-z=(1-j/d)*(u-z)-(j/d)*z by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hk,abs_of_nonneg hp]
  refine (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hp)).trans h)
    (mul_le_mul_of_nonneg_left h₃ hp)).trans ?_
  field_simp
  apply div_le_div_of_nonneg_right _ hd.le
  linarith only [mul_nonneg hj hb]

#print axioms cascade_deriv
#print axioms derivative_jet
#print axioms cascade_next
#print axioms cascade_step
#print axioms partial_error
end EHReflect.Grid
