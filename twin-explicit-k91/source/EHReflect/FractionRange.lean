import EHReflect.FractionLocal

/-! When both arguments lie in the central window, the beta variables are close. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

def radius (ε : ℝ) := ε^4/16

theorem radiusNN (ε : ℝ) : 0 ≤ radius ε := by unfold radius;positivity

theorem closeMix {s x r t ε : ℝ} (h₁ : 1-radius ε ≤ s) (h₂ : s ≤ 1)
    (hx : |2*x-1| ≤ 5*radius ε) (hm : |2*mix x (s-x) r t-1| ≤ 5*radius ε) :
    |V r-V t| ≤ 2*ε^4 := by
  have hy : |2*(s-x)-1| ≤ 7*radius ε := by
    obtain ⟨ha,hb⟩ := abs_le.mp hx
    exact abs_le.mpr ⟨by linarith only [hb,h₁],by linarith only [ha,h₁,h₂]⟩
  have hV (u : ℝ) (z : ℝ) : |z*V u| ≤ |z| := by
    rw [abs_mul,abs_of_nonneg (bounds _).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (bounds _).2
  obtain ⟨hu,hv⟩ := abs_le.mp ((hV r _).trans hx)
  obtain ⟨hp,hq⟩ := abs_le.mp ((hV t _).trans hy)
  obtain ⟨ha,hb⟩ := abs_le.mp hx
  obtain ⟨hc,hd⟩ := abs_le.mp hm
  have he : 22*radius ε ≤ 2*ε^4 := by unfold radius;linarith only [show 0 ≤ ε^4 by positivity]
  unfold mix U at hc hd
  apply abs_le.mpr
  constructor <;> linarith only [hu,hv,hp,hq,ha,hb,hc,hd,he]

def Inside (g : ℝ → ℝ) (w : ℝ) : Prop := ∀ x, w < |2*x-1| → g x = 0

theorem Inside.step {g : ℝ → ℝ} {h ε : ℝ} (hg : Inside g (3*radius ε))
    (hh : 0 ≤ h) (hh' : h ≤ radius ε) : Inside (stepDiff g h) (5*radius ε) := by
  intro x hx
  have hr := radiusNN ε
  have hz : 3*radius ε < |2*(x+h)-1| := by
    by_contra! hat
    obtain ⟨ha,hb⟩ := abs_le.mp hat
    exact not_le.mpr hx (abs_le.mpr ⟨by linarith only [ha,hh'],by linarith only [hb,hh,hr]⟩)
  rw [stepDiff,hg x (by linarith only [hx,hr]),hg _ hz,sub_zero]

#print axioms radiusNN
#print axioms closeMix
#print axioms Inside.step
end EHReflect.Fractional
