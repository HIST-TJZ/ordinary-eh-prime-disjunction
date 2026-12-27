import EHReflect.FractionTranslate
import EHReflect.Triangles

/-! Fubini at the two daughter positions. The upper triangle requires an actual translation of the endpoint. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

variable {s : ℝ} {f : ℝ → ℝ}

def inlet (s : ℝ) (n : ℕ) (f : ℝ → ℝ) (h : ℝ) :=
  ∫ x in (0:ℝ)..s-h, f (x+h) * delta n h x (s-h-x)

def outlet (s : ℝ) (n : ℕ) (f : ℝ → ℝ) (h : ℝ) :=
  ∫ x in (0:ℝ)..s-h, f x * delta n h x (s-h-x)

theorem inletMove (s : ℝ) (n : ℕ) (f : ℝ → ℝ) (h : ℝ) :
    inlet s n f h = ∫ x in h..s, f x * delta n h (x-h) (s-x) := by
  have hh := intervalIntegral.integral_comp_add_right (a:=(0:ℝ)) (b:=s-h)
    (fun x => f x * delta n h (x-h) (s-x)) h
  rw [zero_add,sub_add_cancel] at hh
  unfold inlet
  refine Eq.trans ?_ hh
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [add_sub_cancel_right,show s-(x+h)=s-h-x by ring]

theorem xTriangle (hs : 0 ≤ s) (hf : Continuous f) (n : ℕ) :
    IntervalIntegrable (inlet s n f) volume 0 s ∧
    IntervalIntegrable (fun x => f x*xSum n x (s-x)) volume 0 s ∧
    (∫ h in (0:ℝ)..s, inlet s n f h) =
      ∫ x in (0:ℝ)..s, f x*xSum n x (s-x) := by
  have hx : BoxIntegrable s (fun h x => f x * delta n h (x-h) (s-x)) :=
    box_continuous ((hf.comp continuous_snd).mul
      (deltaCont n continuous_fst (continuous_snd.sub continuous_fst)
        (continuous_const.sub continuous_snd)))
  have he := tri_order hs hx
  simp_rw [show ∀ h, (∫ x in h..s, f x*delta n h (x-h) (s-x)) = inlet s n f h from
    fun h => (inletMove s n f h).symm,intervalIntegral.integral_const_mul,xInt] at he
  exact he

theorem yTriangle (hs : 0 ≤ s) (hf : Continuous f) (n : ℕ) :
    IntervalIntegrable (outlet s n f) volume 0 s ∧
    IntervalIntegrable (fun x => f x*ySum n x (s-x)) volume 0 s ∧
    (∫ h in (0:ℝ)..s, outlet s n f h) =
      ∫ x in (0:ℝ)..s, f x*ySum n x (s-x) := by
  have hy : BoxIntegrable s (fun h x => f x * delta n h x (s-h-x)) :=
    box_continuous ((hf.comp continuous_snd).mul
      (deltaCont n continuous_fst continuous_snd
        ((continuous_const.sub continuous_fst).sub continuous_snd)))
  obtain ⟨h₁,h₂,he⟩ := tri_down hs hy
  have hm : (fun x => ∫ h in (0:ℝ)..s-x, f x*delta n h x (s-h-x)) =
      fun x => f x*ySum n x (s-x) := by
    funext x
    rw [intervalIntegral.integral_const_mul,← yInt]
    congr 1
    apply intervalIntegral.integral_congr
    intro h _
    dsimp only
    rw [show s-h-x=s-x-h by ring]
  rw [hm] at h₂ he
  exact ⟨h₁,h₂,he⟩

#print axioms inletMove
#print axioms xTriangle
#print axioms yTriangle
end EHReflect.Fractional
