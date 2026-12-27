import EHReflect.BalanceShort

/-! Carry the additional uniform bound through the Volterra recursion. -/
noncomputable section
namespace EHReflect.Moments.Balanced
open MeasureTheory Filter Set Topology WindowState

def state (f : Parts → ℝ) (b C D : ℝ) (i : WindowState) :=
  Flat f b C D i.total i.frozen ∧ Rise i.test

variable {n : ℕ} {b C d D : ℝ} {f : Parts → ℝ} {i : WindowState}

theorem state.previous (h : state f b C D i) : WindowState.valid f b C i := ⟨h.1.base,h.2⟩

theorem state.child (h : state f b C D i) (hd : 0 < d) (hs : 2*d ≤ size d i) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 (size d i)), state f b C D (advance d i t) ∧
      size d (advance d i t) = t := by
  have hs' : size d i ≤ i.total := sub_le_self _ (by positivity)
  have hh := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl hs') h.1.child
  have hp : 2*d < i.total := by unfold size at hs; linarith
  filter_upwards [reflect_ae hh] with t ht
  exact ⟨⟨ht,lifted_rise hp h.2⟩,size_advance _ _ _⟩

theorem state.step (h : state f b C D i) (hf : AllTests f) (ht : TailSym f)
    (hb : 0 < b) (hbd : b ≤ d) (hC : 0 ≤ C) (hD : 0 ≤ D) (hn : 0 < n)
    (hs : 2*d ≤ size d i) :
    size d i * mass f d i ≤ d*(d*(8*cost n C D d)) +
      (d*(10*C))*√b*√(size d i) +
      ∫ t in (0:ℝ)..size d i, mass f d (advance d i t) := by
  have hh : 4*d ≤ i.total := by unfold size at hs; linarith
  have he : (∫ t in (0:ℝ)..size d i, mass f d (advance d i t)) =
      ∫ u in (0:ℝ)..size d i, |childIntegral f i.total i.frozen d (lifted i.total d i.test) u| :=
    reflect_int (g:=fun u => |childIntegral f i.total i.frozen d (lifted i.total d i.test) u|)
  rw [he]
  exact recursive h.1 hf ht hb hbd hC hD hn hh h.2

variable {s : ℝ} {w : ℝ → ℝ} {z : Parts}

theorem window_bound (h : Flat f b C D s z) (hf : AllTests f) (ht : TailSym f)
    (hb : 0 < b) (hbd : b ≤ d) (hC : 0 ≤ C) (hD : 0 ≤ D) (hn : 0 < n)
    (hw : Rise w) :
    |testIntegral f s z d w| ≤ 3*(d*(8*cost n C D d))/2 +
      2*(d*(10*C)*√b)/√(2*d) := by
  have hd := hb.trans_le hbd
  have hc := nonneg n hC hD hd
  refine endpoint_band_bound (state f b C D) (size d) (mass f d) (advance d)
    hd hb (show 0 ≤ d*(10*C) by positivity) (show 0 ≤ d*(8*cost n C D d) by positivity)
    (show 0 ≤ 2*C by positivity) ?_ ?_ (fun _ hi => hi.child hd) (fun _ hi => hi.previous.int hf hd)
    (fun _ hi => hi.step hf ht hb hbd hC hD hn) ⟨s,z,w⟩ ⟨h,hw⟩
  · intro i hi
    exact hi.1.base.trivial hf hC hd.le hi.2
  · intro i hi hs
    unfold size at hs
    exact short hi.1 hf ht hb hbd hC hD hn (by linarith) hi.2


#print axioms state.child
#print axioms state.step
#print axioms window_bound
end EHReflect.Moments.Balanced
