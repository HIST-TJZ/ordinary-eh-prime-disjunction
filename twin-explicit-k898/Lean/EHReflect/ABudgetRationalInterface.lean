import EHReflect.ABudgetRationalGrowth
import EHReflect.ABudgetJetProved
import EHReflect.SieveSquare
import EHReflect.TowerEnclosure
noncomputable section
namespace EHReflect.Resolution.ABudget
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff
open Support

theorem rationalBase : SmoothCost 5 (2^20) baseSieve := by
  have hh : Jet (Icc 0 1) 5 (2^20) baseSieve := by
    have hx := jetGateProved.affine_comp (S:=Icc 0 1) (a:=(-1:ℝ)) (b:=1) (le_refl 1)
      (by norm_num : |(-1:ℝ)| ≤ 1) (fun x hx => by constructor <;> linarith only [hx.1,hx.2])
    rw [show baseSieve = (fun x => Real.smoothTransition (1-x)) from rfl]
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using hx
  exact hh.smooth (fun x hx => Short.base_ends x hx.le)

theorem rationalFourthSum {f τ : ℝ} (hf : 0 < f) (hf8 : f ≤ 1/8)
    (hτ : 0 < τ) (ht : τ ≤ f) (d : ℕ) :
    (∑ n ∈ range d, natInt n (τ/2) 1 (testFour (sieveProfile f))) ≤ rationalPeak (2^20)*(1/f) := by
  have h := (rationalFifth hf hf8 (2^20)).2 ((τ/2)/f) (by positivity)
    ((div_le_one hf).mpr (by linarith only [hτ,ht])) 1 (by norm_num) le_rfl
      baseSieve rationalBase base_ends d
  simpa only [Support.cost,rankTotal,mul_div_cancel₀ _ hf.ne',one_mul] using h

theorem rationalPeak99 : Tower.Up 2 (rationalPeak (2^20)) 99 := by
  constructor <;> norm_num [rationalPeak,rationalRun,fineFactor]
#print axioms rationalPeak99
#print axioms rationalBase
#print axioms rationalFourthSum
end EHReflect.Resolution.ABudget
