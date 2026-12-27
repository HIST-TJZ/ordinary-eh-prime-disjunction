import EHReflect.FractionEval
import EHReflect.FractionSpan

/-! Polynomial differences drop one degree. The bilinear energy recursion is linear in its second argument. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

variable {n : ℕ} {p q f : ℝ → ℝ}

theorem step_add (p q : ℝ → ℝ) (h : ℝ) :
    stepDiff (fun x => p x + q x) h = fun x => stepDiff p h x + stepDiff q h x := by
  funext x
  unfold stepDiff
  ring

theorem step_scale (a : ℝ) (p : ℝ → ℝ) (h : ℝ) :
    stepDiff (fun x => a*p x) h = fun x => a*stepDiff p h x := by
  funext x
  exact (mul_sub _ _ _).symm

theorem Span.down (hp : Span (n+1) p) (h : ℝ) : Span n (stepDiff p h) := by
  induction hp with
  | zero =>
    rw [show stepDiff (fun _ => (0:ℝ)) h = fun _ => 0 by ext;simp [stepDiff]]
    exact .zero
  | single i hi =>
    rw [diffTerm]
    exact .scale _ (Span.sum (F:=fun k x => term (i-k) h * term k x)
      fun k hk => .scale _ (.single k (by omega)))
  | add _ _ h₁ h₂ =>
    rw [step_add]
    exact .add h₁ h₂
  | scale a _ ih =>
    rw [step_scale]
    exact .scale a ih

def child (s : ℝ) (f p : ℝ → ℝ) (h : ℝ) :=
  form (s-h) (stepDiff f h) (stepDiff p h)

theorem child_add (hf : Continuous f) (hp : Continuous p) (hq : Continuous q) (s : ℝ) :
    child s f (fun x => p x + q x) = fun h => child s f p h + child s f q h := by
  funext h
  unfold child
  rw [step_add,form_add (stepDiff_continuous hf h)
    (stepDiff_continuous hp h) (stepDiff_continuous hq h)]

theorem child_scale (s a : ℝ) (f p : ℝ → ℝ) :
    child s f (fun x => a*p x) = fun h => a*child s f p h := by
  funext h
  unfold child
  rw [step_scale,form_mul]

theorem formZero (s : ℝ) (f : ℝ → ℝ) : form s f (fun _ => 0) = 0 := by
  simp [form,kernel_zero]

theorem childZero (s : ℝ) (f : ℝ → ℝ) : child s f (fun _ => 0) = fun _ => 0 := by
  funext h
  rw [child,show stepDiff (fun _ => (0:ℝ)) h = fun _ => 0 by ext;simp [stepDiff],formZero]

#print axioms Span.down
#print axioms child_add
#print axioms child_scale
#print axioms formZero
#print axioms childZero
end EHReflect.Fractional
