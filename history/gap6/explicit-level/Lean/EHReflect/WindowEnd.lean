import EHReflect.WindowRec

/-! The actual integral recurrence is a Volterra inequality on unrestricted prefixes. -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Set Filter

structure WindowState where
  total : ℝ
  frozen : Parts
  test : ℝ → ℝ

namespace WindowState
def size (d : ℝ) (i : WindowState) := i.total-2*d
def mass (f : Parts → ℝ) (d : ℝ) (i : WindowState) :=
  |testIntegral f i.total i.frozen d i.test|

def valid (f : Parts → ℝ) (b C : ℝ) (i : WindowState) :=
  Strong f b C i.total i.frozen ∧ Rise i.test

def advance (d : ℝ) (i : WindowState) (t : ℝ) : WindowState :=
  ⟨i.total-(size d i - t),(size d i - t)::i.frozen,lifted i.total d i.test⟩

theorem size_advance (d : ℝ) (i : WindowState) (t : ℝ) : size d (advance d i t) = t := by
  simp only [size,advance]
  ring

variable {n : ℕ} {a b C d : ℝ} {f : Parts → ℝ} {i : WindowState}

theorem valid.child (h : valid f b C i) (hd : 0 < d) (hs : 2*d ≤ size d i) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 (size d i)), valid f b C (advance d i t) ∧
      size d (advance d i t) = t := by
  have hs' : size d i ≤ i.total := sub_le_self _ (by positivity)
  have hh := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl hs') h.1.child
  have hp : 2*d < i.total := by unfold size at hs; linarith
  filter_upwards [reflect_ae hh] with t ht
  exact ⟨⟨ht,lifted_rise hp h.2⟩,size_advance _ _ _⟩

theorem valid.int (h : valid f b C i) (hf : AllTests f) (hd : 0 < d) (hs : 2*d ≤ size d i) :
    IntervalIntegrable (fun t => mass f d (advance d i t)) volume 0 (size d i) := by
  have hp : 2*d < i.total := by unfold size at hs; linarith
  have hi := h.1.child_int hf hd.le (lifted_rise hp h.2)
  have hs' : 0 ≤ size d i := by unfold size; linarith
  have hh : size d i ≤ i.total := sub_le_self _ (by positivity)
  let g := fun u => |childIntegral f i.total i.frozen d (lifted i.total d i.test) u|
  have he : (fun t => mass f d (advance d i t)) = fun t => g (size d i-t) := by
    funext t; rfl
  rw [he]
  have hi' : IntervalIntegrable g volume 0 (size d i) := restrict_start hi le_rfl hs' hh
  exact reflect_interval (g:=g) (s:=size d i) hi'

theorem valid.step (h : valid f b C i) (hf : AllTests f) (ht : TailSym f)
    (hb : 0 < b) (hbd : b ≤ d) (hC : 0 ≤ C) (ha : 0 < a) (hn : 0 < (n:ℝ))
    (hs : 2*d ≤ size d i) :
    size d i * mass f d i ≤ d*(d*(8*shortCost n a b C d)) +
      (d*(10*C))*√b*√(size d i) +
      ∫ t in (0:ℝ)..size d i, mass f d (advance d i t) := by
  have hh : 4*d ≤ i.total := by unfold size at hs; linarith
  have he : (∫ t in (0:ℝ)..size d i, mass f d (advance d i t)) =
      ∫ u in (0:ℝ)..size d i, |childIntegral f i.total i.frozen d (lifted i.total d i.test) u| :=
    reflect_int (g:=fun u => |childIntegral f i.total i.frozen d (lifted i.total d i.test) u|)
  rw [he]
  exact h.1.recursive_bound hf ht hb hbd hC ha hn hh h.2
end WindowState

open WindowState
variable {n : ℕ} {a b s C d : ℝ} {w : ℝ → ℝ} {f : Parts → ℝ} {z : Parts}

theorem Strong.window_bound (h : Strong f b C s z) (hf : AllTests f) (ht : TailSym f)
    (hb : 0 < b) (hbd : b ≤ d) (hC : 0 ≤ C) (ha : 0 < a) (hn : 0 < (n:ℝ))
    (hw : Rise w) :
    |testIntegral f s z d w| ≤ 3*(d*(8*shortCost n a b C d))/2 +
      2*(d*(10*C)*√b)/√(2*d) := by
  have hd := hb.trans_le hbd
  have hD := short_nn n ha hC b d
  refine endpoint_band_bound (valid f b C) (size d) (mass f d) (advance d)
    hd hb (show 0 ≤ d*(10*C) by positivity) (show 0 ≤ d*(8*shortCost n a b C d) by positivity)
    (show 0 ≤ 2*C by positivity) ?_ ?_ (fun _ hi => hi.child hd) (fun _ hi => hi.int hf hd)
    (fun _ hi => hi.step hf ht hb hbd hC ha hn) ⟨s,z,w⟩ ⟨h,hw⟩
  · intro i hi
    exact hi.1.trivial hf hC hd.le hi.2
  · intro i hi hs
    unfold size at hs
    exact hi.1.short hf ht hb hbd hC ha hn (by linarith) hi.2

#print axioms Strong.window_bound
end EHReflect.Moments
