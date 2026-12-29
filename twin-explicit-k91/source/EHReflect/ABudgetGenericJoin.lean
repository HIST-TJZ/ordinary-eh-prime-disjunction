import EHReflect.ABudgetGenericEndpoint
import EHReflect.ABudgetForwardBudget
import EHReflect.ABudgetCalibration
import EHReflect.CoupleInterior
import EHReflect.CoupleInterior
noncomputable section
namespace EHReflect.Resolution.ABudget
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Tower Tilt Path Moments Moments.Completion
open scoped ContDiff
open ABudgetCalibration Tower

theorem forwardSharperGeneric {b A M : ℝ} {a : Parts → ℝ}
    (hb : 0 < b) (hA : 0 ≤ A) (ha : Completion a M b 0 A) :
    Almost (fun t => |error (signed M a) t| ≤ forwardBudget A) ∧
    Almost (fun t => |error (error (signed M a)) t| ≤ forwardBudget A*b) := by
  constructor
  · intro n
    filter_upwards [ha.small_signed hb le_rfl hA n] with t ht
    apply ht.trans
    unfold forwardBudget Moments.cutoff
    rw [add_zero, div_le_iff₀ hb]
    nlinarith only [mul_nonneg hA hb.le]
  · intro n
    filter_upwards [ha.small_twice hb le_rfl hA n] with t ht
    apply ht.trans
    unfold forwardBudget Moments.cutoff
    rw [add_zero, div_le_iff₀ hb]
    ring_nf; exact le_rfl

theorem bridgeGeneric {a c : Parts → ℝ} {M A b d : ℝ} {n k : ℕ}
    (hb : 0 < b) (hb1 : b ≤ 1) (hd : 0 < d) (hd1 : d ≤ 1/256)
    (hn : 1 ≤ 2^n*b) (hk : d ≤ 2^k*b) (hA : 0 ≤ A)
    (ha : Completion a M b 0 A)
    (hs : c [1]*switchWindow d = switchMoment a d) :
    2*M-c [1] ≤ (8+8*(k:ℝ))*(2+8*(n:ℝ))*(256/253)*forwardBudget A*(b/d) +
      (∫ l,a l ∂simplex 2 1)/switchWindow d := by
  obtain ⟨h₁,h₂⟩ := forwardSharperGeneric hb hA ha
  have h := exactEndpointGeneral hb hb1 hd hd1 hn hk
    (signed_all ha.basic M) (signed_sym ha.symm M) (forwardBudget_nn hA) h₁ h₂
  have hj := (switchWindow_bounds hd (by linarith only [hd1])).1
  have hz := switch_defect ha.basic ha.symm ha.positive M hd (by linarith only [hd1])
  rw [← hs] at hz
  have hneg := (le_div_iff₀ hj).mp (abs_le.mp h).1
  apply le_of_mul_le_mul_right _ hj
  rw [add_mul,div_mul_cancel₀ _ hj.ne']
  linarith only [hz,hneg]

/-- Arbitrary physical b,d, with only explicit depth and cover inequalities. -/
theorem joinedGeneric {a c : Parts → ℝ} {M A b d : ℝ} {n k D G l : ℕ}
    (hb : 0 < b) (hb1 : b ≤ 1) (hd : 0 < d) (hd1 : d ≤ 1/256)
    (hbd : b ≤ d) (hn : 1 ≤ 2^n*b) (hk : d ≤ 2^k*b)
    (hD : 1 ≤ 2^D*d) (hDlim : D ≤ 1023) (hA : 0 ≤ A)
    (ha : Completion a M b 0 A)
    (hs : c [1]*switchWindow d = switchMoment a d)
    (hc : Completion c M b (2*d) A)
    {w : Word} (hlen : 0 < w.length) (hpos : 0 ∉ w) (ho : Even w.length)
    (hu : Up 2 (grade w:ℝ) G) (hr : w.length ≤ 2^l) (hg : G ≤ 2^l) :
    integralMom c w ≤ 64*(grade w:ℝ)^2*(2^l)^2*budget A*2^13*(d^2/b) +
      (8+8*(k:ℝ))*(2+8*(n:ℝ))*(256/253)*forwardBudget A*(b/d) +
      (∫ t,a t ∂simplex 2 1)/switchWindow d := by
  obtain ⟨h₁,h₂⟩ := calibrated hc hA hb hbd
  have hf := signed_all hc.basic M
  have ht := signed_sym hc.symm M
  have hC := mul_nonneg (budget_nn hA) (div_nonneg hd.le hb.le)
  have hd' := Balanced.all hf ht hd hC h₁ h₂ hD
  have hx : (grade w:ℝ) ≤ 2^G := by simpa only [zpow_natCast] using hu.hi
  have ht' := scale_cap hC hd hDlim
  have hh := Coupled.ranked hf ht
    ((mul_nonneg hC hd.le).trans ((show budget A*(d/b)*d ≤ 2*(budget A*(d/b))*d by
        linarith only [mul_nonneg hC hd.le]).trans (Balanced.increase hC hd _))) hd' hlen hpos hx hr hg
  rw [← even_moment hc.basic M hlen ho] at hh
  have hcost := (abs_le.mp hh).2.trans (mul_le_mul_of_nonneg_left ht' (by positivity))
  have he := bridgeGeneric hb hb1 hd hd1 hn hk hA ha hs
  refine (show integralMom c w ≤ _ from le_trans (le_of_eq (by ring : integralMom c w =
    (integralMom c w - (2*M-c [1])) + (2*M-c [1]))) (add_le_add hcost he)).trans_eq ?_
  ring

#print axioms forwardSharperGeneric
#print axioms bridgeGeneric
#print axioms joinedGeneric
end EHReflect.Resolution.ABudget
