import EHReflect.ABudgetGenericJoin
import EHReflect.ABudgetQuarterCalibration
noncomputable section
namespace EHReflect.Resolution.ABudget
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Tower Tilt Path Moments Moments.Completion
open scoped ContDiff
open ABudgetCalibration Tower
/-- Arbitrary physical b,d, with only explicit depth and cover inequalities. -/
theorem joinedQuarter {a c : Parts → ℝ} {M A b d : ℝ} {n k D G l : ℕ}
    (hb : 0 < b) (hb1 : b ≤ 1) (hd : 0 < d) (hd1 : d ≤ 1/256)
    (hbd : 4*b ≤ d) (hn : 1 ≤ 2^n*b) (hk : d ≤ 2^k*b)
    (hD : 1 ≤ 2^D*d) (hA : 0 ≤ A)
    (ha : Completion a M b 0 A)
    (hs : c [1]*switchWindow d = switchMoment a d)
    (hc : Completion c M b (2*d) A)
    {w : Word} (hlen : 0 < w.length) (hpos : 0 ∉ w) (ho : Even w.length)
    (hu : Up 2 (grade w:ℝ) G) (hr : w.length ≤ 2^l) (hg : G ≤ 2^l) :
    integralMom c w ≤ 64*(grade w:ℝ)^2*(2^l)^2*shiftedBudget A*(2+8*(D:ℝ))*(d^2/b) +
      (8+8*(k:ℝ))*(2+8*(n:ℝ))*(256/253)*forwardBudget A*(b/d) +
      (∫ t,a t ∂simplex 2 1)/switchWindow d := by
  obtain ⟨h₁,h₂⟩ := calibratedQuarter hc hA hb hbd
  have hf := signed_all hc.basic M
  have ht := signed_sym hc.symm M
  have hC := mul_nonneg ((show 0 ≤ shiftedBudget A by unfold shiftedBudget; positivity)) (div_nonneg hd.le hb.le)
  have hd' := Balanced.all hf ht hd hC h₁ h₂ hD
  have hx : (grade w:ℝ) ≤ 2^G := by simpa only [zpow_natCast] using hu.hi
  have ht' := scale_cap_exact (C := shiftedBudget A*(d/b)) (b := d) D
  have hh := Coupled.ranked hf ht
    ((mul_nonneg hC hd.le).trans ((show shiftedBudget A*(d/b)*d ≤ 2*(shiftedBudget A*(d/b))*d by
        linarith only [mul_nonneg hC hd.le]).trans (Balanced.increase hC hd _))) hd' hlen hpos hx hr hg
  rw [← even_moment hc.basic M hlen ho] at hh
  have hcost := (abs_le.mp hh).2.trans (mul_le_mul_of_nonneg_left ht'.le (by positivity))
  have he := bridgeGeneric hb hb1 hd hd1 hn hk hA ha hs
  refine (show integralMom c w ≤ _ from le_trans (le_of_eq (by ring : integralMom c w =
    (integralMom c w - (2*M-c [1])) + (2*M-c [1]))) (add_le_add hcost he)).trans_eq ?_
  ring


#print axioms joinedQuarter
end EHReflect.Resolution.ABudget
