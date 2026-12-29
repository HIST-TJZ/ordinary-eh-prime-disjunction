import EHReflect.FractionChild

/-! Exact polynomial recursion and positivity, with strictly smaller degree in the recursive term. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

variable {n : ℕ} {p f : ℝ → ℝ} {s : ℝ}

theorem childTerm (s : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    child s f (term n) = pairChild s f n := by
  funext h
  rcases lt_trichotomy 0 (s-h) with hl|hz|hl
  · exact formDiff hl f n
  · rw [child,pairChild,form,← hz]
    simp
  apply intervalIntegral.integral_congr
  intro x _
  exact congrArg (fun a => stepDiff f h x * a)
    (kernelDiff (by rw [add_sub_cancel];exact hl.ne : x+(s-h-x)≠0) _ _)

theorem Span.split (hp : Span n p) (hs : 0 < s) (hf : Continuous f) :
    IntervalIntegrable (child s f p) volume 0 s ∧
    s*form s f p = tilt*((∫ x in (0:ℝ)..s, f x)*(∫ x in (0:ℝ)..s, p x) +
      ∫ h in (0:ℝ)..s, child s f p h) := by
  induction hp with
  | zero =>
    rw [childZero,formZero]
    exact ⟨continuous_const.intervalIntegrable _ _,by simp⟩
  | single i _ =>
    rw [childTerm,formTerm hs,termInt]
    exact termIdentity hs.le hf i
  | add hp hq h₁ h₂ =>
    rw [child_add hf hp.cont hq.cont,form_add hf hp.cont hq.cont,
      intervalIntegral.integral_add h₁.1 h₂.1,
      intervalIntegral.integral_add (hp.cont.intervalIntegrable _ _) (hq.cont.intervalIntegrable _ _)]
    exact ⟨h₁.1.add h₂.1,by linear_combination h₁.2 + h₂.2⟩
  | scale a hp h =>
    rw [child_scale,form_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    exact ⟨h.1.const_mul _,by linear_combination a * h.2⟩

theorem Span.square (hp : Span n p) (hs : 0 < s) :
    s*form s p p = tilt*((∫ x in (0:ℝ)..s, p x)^2 +
      ∫ h in (0:ℝ)..s, child s p p h) := by
  rw [sq]
  exact (hp.split hs hp.cont).2

theorem Span.positive (hp : Span n p) (hs : 0 ≤ s) : 0 ≤ form s p p := by
  induction n generalizing p s with
  | zero => rw [hp.zero_eq,formZero]
  | succ n ih =>
    rcases hs.eq_or_lt with he|he
    · rw [← he];simp [form]
    apply nonneg_of_mul_nonneg_right _ he
    rw [hp.square he]
    apply mul_nonneg tilt_pos.le
    apply add_nonneg (sq_nonneg _)
    apply intervalIntegral.integral_nonneg hs
    intro h hh
    exact ih (hp.down h) (sub_nonneg.mpr hh.2)

#print axioms childTerm
#print axioms Span.split
#print axioms Span.square
#print axioms Span.positive
end EHReflect.Fractional
