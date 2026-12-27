import EHReflect.Triangles
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! A derivative square decomposes into the rank-one boundary term and
the mean derivative square of lower-total finite differences. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set

def stepDiff (F : ℝ → ℝ) (h t : ℝ) : ℝ := F t - F (t+h)
def energy (s : ℝ) (g : ℝ → ℝ) := ∫ t in (0:ℝ)..s, g t ^ 2

theorem stepDiff_deriv {F g : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (g t) t)
    (h t : ℝ) : HasDerivAt (stepDiff F h) (stepDiff g h t) t := by
  exact (hF t).sub ((hF (t+h)).comp_add_const t h)

theorem stepDiff_continuous {g : ℝ → ℝ} (hg : Continuous g)
    (h : ℝ) : Continuous (stepDiff g h) :=
  hg.sub (hg.comp (continuous_id.add continuous_const))

theorem inner_square (s : ℝ) (g : ℝ → ℝ) (hg : Continuous g) (a : ℝ) :
    (∫ y in (0:ℝ)..s, (a-g y)^2) =
      s * a^2 + energy s g - 2 * a * (∫ y in (0:ℝ)..s, g y) := by
  have h₁ : Continuous (fun y => a^2 + g y ^ 2) := continuous_const.add (hg.pow 2)
  have h₂ : Continuous (fun y => 2*a * g y) := continuous_const.mul hg
  have h : (fun y => (a-g y)^2) = (fun y => a^2 + g y ^ 2 - 2*a * g y) := by
    funext y; ring
  unfold energy
  rw [h,intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) ((hg.pow 2).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul]

theorem full_square (s : ℝ) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ x in (0:ℝ)..s, ∫ y in (0:ℝ)..s, (g x-g y)^2) =
      2 * s * energy s g - 2 * (∫ x in (0:ℝ)..s, g x)^2 := by
  have h₁ : Continuous (fun x => s * g x^2 + energy s g) :=
    (continuous_const.mul (hg.pow 2)).add continuous_const
  have h₂ : Continuous (fun x => 2*g x * (∫ y in (0:ℝ)..s, g y)) :=
    (continuous_const.mul hg).mul continuous_const
  simp_rw [inner_square s g hg]
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_add ((continuous_const.mul (hg.pow 2)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
  unfold energy
  ring

theorem upper_triangle_variance {s : ℝ} (hs : 0 ≤ s) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x in (0:ℝ)..s, ∫ y in x..s, (g x-g y)^2) =
      s * energy s g - (∫ x in (0:ℝ)..s, g x)^2 := by
  have hf : BoxIntegrable s (fun x y => (g x-g y)^2) := by
    apply box_continuous
    exact ((hg.comp continuous_fst).sub (hg.comp continuous_snd)).pow 2
  obtain ⟨h₁,h₂,h₃⟩ := tri_order hs hf
  have he : (∫ x in (0:ℝ)..s, ∫ y in (0:ℝ)..s, (g x-g y)^2) =
      (∫ x in (0:ℝ)..s, ∫ y in x..s, (g x-g y)^2) +
      (∫ y in (0:ℝ)..s, ∫ x in (0:ℝ)..y, (g x-g y)^2) := by
    rw [← intervalIntegral.integral_add h₁ h₂]
    apply intervalIntegral.integral_congr
    intro x _
    have hh : Continuous (fun y => (g x-g y)^2) := (continuous_const.sub hg).pow 2
    have he' : (fun y => (g y-g x)^2) = (fun y => (g x-g y)^2) := by
      funext y; ring
    dsimp
    rw [he',add_comm]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hh.intervalIntegrable _ _) (hh.intervalIntegrable _ _)).symm
  rw [full_square s g hg] at he
  linarith only [he,h₃]

theorem triangular_variance {s : ℝ} (hs : 0 ≤ s) {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun h => energy (s-h) (stepDiff g h)) volume 0 s ∧
    (∫ h in (0:ℝ)..s, energy (s-h) (stepDiff g h)) =
      s * energy s g - (∫ x in (0:ℝ)..s, g x)^2 := by
  have hf : BoxIntegrable s (fun h t => (g t - g (t+h))^2) := by
    apply box_continuous
    exact ((hg.comp continuous_snd).sub
      (hg.comp (continuous_snd.add continuous_fst))).pow 2
  obtain ⟨h₁,_,h₃⟩ := tri_down hs hf
  refine ⟨h₁, h₃.trans ?_⟩
  rw [← upper_triangle_variance hs hg]
  apply intervalIntegral.integral_congr
  intro t ht
  have h := intervalIntegral.integral_comp_add_left (a:=(0:ℝ)) (b:=s-t)
    (fun y => (g t - g y)^2) t
  simpa only [add_zero,add_sub_cancel] using h

theorem variance_step {s : ℝ} (hs : 0 ≤ s) {F g : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (g t) t) (hg : Continuous g) :
    (F 0 - F s)^2 + (∫ h in (0:ℝ)..s, energy (s-h) (stepDiff g h)) = s * energy s g := by
  rw [(triangular_variance hs hg).2,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hg.intervalIntegrable _ _)]
  ring

#print axioms variance_step
end EHReflect
