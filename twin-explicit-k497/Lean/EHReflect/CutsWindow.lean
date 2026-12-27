import EHReflect.CutsShort

/-! Propagate the short bound to the full endpoint window by the Volterra inequality. -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Filter Set
namespace WindowState
variable {n : ℕ} {b C d : ℝ} {f : Parts → ℝ} {i : WindowState}

theorem valid.cut_step (h : valid f b C i) (hf : AllTests f) (ht : TailSym f)
    (hb : 0 < b) (hbd : b ≤ d) (hC : 0 ≤ C) (hn : 0 < n)
    (hs : 2*d ≤ size d i) :
    size d i * mass f d i ≤ d*(d*(8*cutCost n b C d)) +
      (d*(10*C))*√b*√(size d i) +
      ∫ t in (0:ℝ)..size d i, mass f d (advance d i t) := by
  have hh : 4*d ≤ i.total := by unfold size at hs; linarith
  have he : (∫ t in (0:ℝ)..size d i, mass f d (advance d i t)) =
      ∫ u in (0:ℝ)..size d i, |childIntegral f i.total i.frozen d (lifted i.total d i.test) u| :=
    reflect_int (g:=fun u => |childIntegral f i.total i.frozen d (lifted i.total d i.test) u|)
  rw [he]
  exact h.1.cut_recursive hf ht hb hbd hC hn hh h.2
end WindowState

open WindowState
variable {n : ℕ} {b s C d : ℝ} {w : ℝ → ℝ} {f : Parts → ℝ} {z : Parts}

theorem Strong.cut_window (h : Strong f b C s z) (hf : AllTests f) (ht : TailSym f)
    (hb : 0 < b) (hbd : b ≤ d) (hC : 0 ≤ C) (hn : 0 < n)
    (hw : Rise w) :
    |testIntegral f s z d w| ≤ 3*(d*(8*cutCost n b C d))/2 +
      2*(d*(10*C)*√b)/√(2*d) := by
  have hd := hb.trans_le hbd
  have hD := cut_nn n hC b d
  refine endpoint_band_bound (valid f b C) (size d) (mass f d) (advance d)
    hd hb (show 0 ≤ d*(10*C) by positivity) (show 0 ≤ d*(8*cutCost n b C d) by positivity)
    (show 0 ≤ 2*C by positivity) ?_ ?_ (fun _ hi => hi.child hd) (fun _ hi => hi.int hf hd)
    (fun _ hi => hi.cut_step hf ht hb hbd hC hn) ⟨s,z,w⟩ ⟨h,hw⟩
  · intro i hi
    exact hi.1.trivial hf hC hd.le hi.2
  · intro i hi hs
    unfold size at hs
    exact hi.1.cut_short hf ht hb hbd hC hn (by linarith) hi.2

#print axioms Strong.cut_window
end EHReflect.Moments
