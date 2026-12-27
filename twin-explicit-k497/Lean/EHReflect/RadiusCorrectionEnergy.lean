import EHReflect.RadiusCorrectionN
import EHReflect.Radius47Jet

noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Set Moments Grid

theorem coeffs_step_bound {d : ℕ} (hd : 0<d) {m : ℕ} {f : ℝ → ℝ} {B : ℕ → ℝ}
    (h : ∀ k<m, Bend (restN d k f) (B k)) {i j : ℕ} (hj : j+i<d) :
    |(d:ℝ)*step (step (coeffs d m f) i) 1 j| ≤
      (∑ k ∈ range m,B k)*(i/d) := by
  induction m generalizing f B with
  | zero => simp [coeffs,step]
  | succ m ih =>
    have h0 : Bend f (B 0) := h 0 (Nat.succ_pos _)
    have ht : ∀ k<m, Bend (restN d k (miss d f)) (B (k+1)) := fun k hk =>
      h (k+1) (Nat.succ_lt_succ hk)
    have hsum := ih ht
    have hfirst := h0.gap hd hj
    rw [← change_step] at hfirst
    have he : (d:ℝ)*step (step (coeffs d (m+1) f) i) 1 j =
        (d:ℝ)*step (step (sample d f) i) 1 j +
        (d:ℝ)*step (step (coeffs d m (miss d f)) i) 1 j := by
      simp only [step,coeffs]
      ring
    rw [he,sum_range_succ']
    exact ((abs_add_le _ _).trans (add_le_add hfirst hsum)).trans_eq (by ring)

theorem jet2_bend {f : ℝ → ℝ} {B : ℝ} (h : Jet (Icc 0 1) 2 B f) : Bend f B :=
  ⟨h.next.1,⟨h.next.2.next.1,h.next.2.next.2.bound⟩⟩

#print axioms coeffs_step_bound
#print axioms jet2_bend
end EHReflect.Resolution.Radius
