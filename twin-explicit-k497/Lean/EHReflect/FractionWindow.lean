import EHReflect.FractionRange
import EHReflect.FractionStrip

/-! A centered derivative of width order ε⁴ has tilted square cost of order ε⁶. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

variable {s ε M x : ℝ} {g : ℝ → ℝ}

theorem windowPoint (he : 0 < ε) (hM : 0 ≤ M) (hs : 0 < s)
    (h₁ : 1-radius ε ≤ s) (h₂ : s ≤ 1)
    (hg : Continuous g) (hm : ∀ z, |g z| ≤ M) (hz : Inside g (5*radius ε))
    (hx : x ∈ Icc 0 s) : g x*kernel g x (s-x) ≤ 4608*M^2*ε^2 := by
  rw [← kernel_mul,kernel,add_sub_cancel,div_le_iff₀ hs]
  have h := intPair (continuous_const.mul hg : Continuous (fun z => g x*g z)) x (s-x)
  refine (strip (C:=s*M^2) he (by positivity) h ?_ ?_).trans (by apply le_of_eq;ring)
  · intro r _ t _
    have hp := (mixRange hx.1 (sub_nonneg.mpr hx.2) r t).2
    rw [add_sub_cancel] at hp
    have hb (z : ℝ) : g x*g z ≤ M^2 := by
      rw [sq]
      exact (le_abs_self _).trans (by
        rw [abs_mul];exact mul_le_mul (hm x) (hm z) (abs_nonneg _) hM)
    exact (mul_le_mul_of_nonneg_left (hb _) hp.1).trans
      (mul_le_mul_of_nonneg_right hp.2 (sq_nonneg _))
  · intro r _ t _ ht
    change pay x (s-x) r t * (g x * g (mix x (s-x) r t)) = 0
    by_cases hx' : |2*x-1| ≤ 5*radius ε
    · have hu : 5*radius ε < |2*mix x (s-x) r t-1| := by
        by_contra! h'
        exact not_le.mpr ht (closeMix h₁ h₂ hx' h')
      rw [hz _ hu,mul_zero,mul_zero]
    · rw [hz x (lt_of_not_ge hx'),zero_mul,mul_zero]

theorem window (he : 0 < ε) (hM : 0 ≤ M) (hs : 0 < s)
    (h₁ : 1-radius ε ≤ s) (h₂ : s ≤ 1)
    (hg : Continuous g) (hm : ∀ z, |g z| ≤ M) (hz : Inside g (5*radius ε)) :
    form s g g ≤ 1440*ε^6*M^2 := by
  have hr := radiusNN ε
  refine (localIntegral (a:=(1-5*radius ε)/2) (b:=(1+5*radius ε)/2)
    hs.le (by linarith only [hr]) (by positivity) (hg.mul (along hg s))
    (fun _ hx => windowPoint he hM hs h₁ h₂ hg hm hz hx) ?_).trans (by unfold radius;apply le_of_eq;ring)
  intro x _ hx
  have ht : 5*radius ε < |2*x-1| := by
    by_contra! h'
    obtain ⟨ha,hb⟩ := abs_le.mp h'
    exact hx ⟨by linarith only [ha],by linarith only [hb]⟩
  rw [hz _ ht,zero_mul]

#print axioms windowPoint
#print axioms window
end EHReflect.Fractional
