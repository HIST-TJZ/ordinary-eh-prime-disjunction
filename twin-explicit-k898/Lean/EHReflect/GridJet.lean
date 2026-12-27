import EHReflect.GridCascadeBound

/-! One Bernstein residual turns a jet of order n+2 into a jet of order n with an explicit gain of a full power of the degree. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments Resolution Set

variable {f : ℝ → ℝ} {d j n m : ℕ} {B : ℝ}

theorem derivative_miss (hd : 0 < d) (hj : m+j=d) (hh : n ≤ m) (h : j+n ≤ 8)
    (hf : Jet (Icc 0 1) (j+n+2) B f) :
    Jet (Icc 0 1) n (128*B/d) (fun x =>
      Leibniz.D j f x-curve m (sample d (cascade d j f)) x) := by
  induction n generalizing j m with
  | zero =>
    have hb := hf.nn
    exact ⟨by positivity,fun _ hx => cascade_approx hd hj (by omega) hf hx,
      (derivative_jet j 2 hf).cont.sub (curve_cont _ _)⟩
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hb := hf.nn
      have hf' := derivative_jet j (n+3) (by
        rw [show j+(n+3) = j+(n+1)+2 by omega]
        exact hf : Jet (Icc 0 1) (j+(n+3)) B f)
      refine ⟨by positivity,fun _ hx =>
        cascade_approx hd hj (by omega) (jet_cut (by omega) hf) hx,
        fun x => Leibniz.D (j+1) f x-curve m (sample d (cascade d (j+1) f)) x,?_,
        ih (by omega) (by omega) (by omega) (jet_cut (by omega) hf)⟩
      intro x
      rw [cascade_next hj]
      exact (hf'.next.1 x).sub (curve_deriv m _ x)

theorem miss_jet (hd : 8 ≤ d) (hn : n ≤ 8) (hf : Jet (Icc 0 1) (n+2) B f) :
    Jet (Icc 0 1) n (128*B/d) (miss d f) := by
  have hu : Jet (Icc 0 1) (0+n+2) B f := by simpa using hf
  exact derivative_miss (by omega : 0 < d) (show d+0=d by rfl) (hn.trans hd) (by omega) hu

def defect4 (d : ℕ) (f : ℝ → ℝ) := miss d (miss d (miss d (miss d f)))

theorem high_jet (hd : 8 ≤ d) (hf : Jet (Icc 0 1) 9 B f) :
    Jet (Icc 0 1) 1 ((128/(d:ℝ))^4*B) (defect4 d f) := by
  have h₁ := miss_jet hd (by decide : 7 ≤ 8) hf
  have h₂ := miss_jet hd (by decide : 5 ≤ 8) h₁
  have h₃ := miss_jet hd (by decide : 3 ≤ 8) h₂
  have h₄ := miss_jet hd (by decide : 1 ≤ 8) h₃
  exact h₄.mono (subset_refl _) (le_of_eq (by ring))

#print axioms derivative_miss
#print axioms miss_jet
#print axioms high_jet
end EHReflect.Grid
