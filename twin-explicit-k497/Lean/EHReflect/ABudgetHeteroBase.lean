import EHReflect.ABudgetHeteroGrowth
noncomputable section
namespace EHReflect.Resolution.ABudget
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff
open Interval Leibniz
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem heteroCap_mono {i j : ℕ} (hij : i≤j) (hj : j≤5) : (heteroCap i:ℝ)≤(heteroCap j:ℝ) := by
  have hi := hij.trans hj
  interval_cases i <;> interval_cases j <;> norm_num [heteroCap]

theorem heteroBase (j : ℕ) (hj : j≤5) : SmoothCost j (heteroCap j:ℝ) baseSieve := by
  have hb : 0≤(heteroCap j:ℝ) := by interval_cases j <;> norm_num [heteroCap]
  have H (i k : ℕ) (hij : i+k≤j) : Jet (Icc (0:ℝ) 1) k (heteroCap j:ℝ) (D i Real.smoothTransition) := by
    have hi : i≤j := by omega
    have hD (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |D i Real.smoothTransition x| ≤ (heteroCap j:ℝ) :=
      (allDerivativeHetero i (hi.trans hj) x hx).trans (heteroCap_mono hi hj)
    induction k generalizing i with
    | zero => exact ⟨hb,hD,continuousD localSmoothTower i⟩
    | succ k ih => exact ⟨hb,hD,_,localSmoothTower i,ih (i+1) (by omega) (by omega) (fun x hx => (allDerivativeHetero (i+1) (by omega) x hx).trans (heteroCap_mono (by omega) hj))⟩
  have hh : Jet (Icc 0 1) j (heteroCap j:ℝ) baseSieve := by
    have hx := (H 0 j (by omega)).affine_comp (S:=Icc 0 1) (a:=(-1:ℝ)) (b:=1) (le_refl 1)
      (by norm_num : |(-1:ℝ)| ≤ 1) (fun x hx => by constructor <;> linarith only [hx.1,hx.2])
    rw [show baseSieve = (fun x => Real.smoothTransition (1-x)) from rfl]
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using hx
  exact hh.smooth (fun x hx => Short.base_ends x hx.le)

theorem mixedBase : Support.Mixed 0 baseSieve := by intro j hj; simpa using heteroBase j (by omega)

#print axioms mixedBase
end EHReflect.Resolution.ABudget
