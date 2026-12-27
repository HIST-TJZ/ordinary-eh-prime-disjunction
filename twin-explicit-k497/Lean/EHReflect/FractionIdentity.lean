import EHReflect.FractionTriangles
import EHReflect.ReferenceSquare

/-! The bilinear splitting identity with the second input a single monomial. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

variable {s : ℝ} {f : ℝ → ℝ}

def pairTerm (s : ℝ) (f : ℝ → ℝ) (n : ℕ) :=
  ∫ x in (0:ℝ)..s, f x*symbol n x (s-x)

def pairChild (s : ℝ) (f : ℝ → ℝ) (n : ℕ) (h : ℝ) :=
  ∫ x in (0:ℝ)..s-h, stepDiff f h x * (-delta n h x (s-h-x))

theorem child_eq (s : ℝ) (hf : Continuous f) (n : ℕ) :
    pairChild s f n = fun h => inlet s n f h - outlet s n f h := by
  funext h
  have hd := deltaCont n (continuous_const (y:=h)) continuous_id'
    (continuous_const (y:=s-h) |>.sub continuous_id')
  have hf' : Continuous (fun x => f (x+h)) := hf.comp (continuous_id'.add continuous_const)
  rw [pairChild,inlet,outlet,← intervalIntegral.integral_sub
    ((hf'.mul hd).intervalIntegrable _ _)
    ((hf.mul hd).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [stepDiff]
  ring

theorem termIdentity (hs : 0 ≤ s) (hf : Continuous f) (n : ℕ) :
    IntervalIntegrable (pairChild s f n) volume 0 s ∧
    s*pairTerm s f n = tilt*((∫ x in (0:ℝ)..s, f x)*term (n+1) s +
      ∫ h in (0:ℝ)..s, pairChild s f n h) := by
  obtain ⟨hx,hx',hex⟩ := xTriangle hs hf n
  obtain ⟨hy,hy',hey⟩ := yTriangle hs hf n
  rw [child_eq s hf]
  refine ⟨hx.sub hy,?_⟩
  rw [pairTerm,intervalIntegral.integral_sub hx hy,hex,hey,
    ← intervalIntegral.integral_sub hx' hy',← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add ((hf.intervalIntegrable _ _).mul_const _) (hx'.sub hy'),
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  have he := spread n x (s-x)
  rw [add_sub_cancel] at he
  linear_combination f x * he

#print axioms child_eq
#print axioms termIdentity
end EHReflect.Fractional
