import EHReflect.DualLift

/-! The coefficient 3/2 is paid by the two orderings of a residual
pair. The third term has coefficient one because 3! equals six. -/
noncomputable section
namespace EHReflect.Limit
open MeasureTheory Filter Set Topology Moments

def quadRow (a c : Pair → Parts) (b : ℝ) (n : ℕ) (f : Parts → ℝ) : Pair → ℝ :=
  marked a c b n (Lift id firstVal f) +
    marked a c b (n+1) (Lift fuse (fun _ => 1) f)

def cubeRow (a c : Pair → Parts) (b : ℝ) (n : ℕ) (f : Parts → ℝ) : Pair → ℝ :=
  marked a c b n (Lift id (fun t => firstVal t^2) f) +
    marked a c b (n+1) (Lift fuse (fun t => 3/2*firstVal t) f) +
    marked a c b (n+2) (Lift (fuse ∘ fuse) (fun _ => 1) f)

def quadMain (M : ℝ) (t : Parts) := 2*firstVal t*M
def cubeMain (M : ℝ) (t : Parts) := 3*firstVal t^2*M

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι → Row β Pair} {a c : Pair → Parts}
    {d f : Parts → ℝ} {b δ C : ℝ}
    (h : Family u (samples R a c b δ) C d) (hs : unitRows u R a)
    (hδ : 0 < δ) (n : ℕ) (hc : Continuous f) (hf : Large δ f) (M : ℝ)
include h hs hδ hc hf

theorem Family.quadratic :
    Tendsto (fun i => (R i).eval (quadRow a c b n f) - dual n (quadMain M) f)
      u (𝓝 (dual n (quad M d) f)) := by
  have hv : STest (n+1) firstVal := STest.coord _ _
  have hb := (h.tests _).branch_test (Nat.succ_pos n)
  have hm : STest (n+1) (fun t => 2*firstVal t*M) :=
    ((STest.const _ 2).mul hv).mul (STest.const _ M)
  have he := h.double hs hδ n (continuous_const (y:=(1:ℝ))) hc hf
  simp only [one_mul] at he
  have h₁ := h.single hs hδ n firstVal_cont hc hf
  unfold quad
  simp only [quadRow,Row.add]
  rw [dual_sub ((hv.mul (h.tests _)).add hb) hm hc,dual_add (hv.mul (h.tests _)) hb hc]
  exact (h₁.add he).sub_const _

theorem Family.cubical :
    Tendsto (fun i => (R i).eval (cubeRow a c b n f) - dual n (cubeMain M) f)
      u (𝓝 (dual n (cubic M d) f)) := by
  have hv : STest (n+1) firstVal := STest.coord _ _
  have hb := (h.tests _).branch_test (Nat.succ_pos n)
  have hbb := ((h.tests _).branch_test (Nat.succ_pos (n+1))).branch_test (Nat.succ_pos n)
  have hm : STest (n+1) (fun t => 3*firstVal t^2*M) :=
    ((STest.const _ 3).mul (hv.pow 2)).mul (STest.const _ M)
  have hn := (hv.pow 2).mul (h.tests _)
  have hk := ((STest.const _ (3/2)).mul hv).mul hb
  have h₁ := h.single hs hδ n (firstVal_cont.pow 2) hc hf
  have h₂ := h.double hs hδ n ((continuous_const (y:=(3/2:ℝ))).mul firstVal_cont) hc hf
  have h₃ := h.triple hs hδ n hc hf
  unfold cubic
  simp only [cubeRow,Row.add]
  rw [dual_sub ((hn.add hk).add hbb) hm hc,dual_add (hn.add hk) hbb hc,dual_add hn hk hc]
  exact ((h₁.add h₂).add h₃).sub_const _

#print axioms Family.quadratic
#print axioms Family.cubical
end EHReflect.Limit
