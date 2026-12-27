import EHReflect.MarginNormalize

/-! The front scale in the endpoint and the rear scale in the mixed estimate are independently chosen. -/
noncomputable section
namespace EHReflect.Resolution.Margin
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Tower Tilt
open scoped ContDiff

open Weighted Separate Path Moments Moments.Completion

variable {a c : Parts → ℝ} {M A : ℝ} {m z I : ℕ}

theorem bridge (hm : 2 ≤ (2:ℕ)^m) (hz : 1 ≤ z)
    (hd : 64*m ≤ 1023) (hk : I ≤ 150) (hrat : 50*z+2*I=64*m) (hA : 0 ≤ A)
    (ha : Completion a M (width (2^m)) 0 A)
    (hs : c [1]*switchWindow (band (2^z)) = switchMoment a (band (2^z))) :
    2*M-c [1] ≤ 2^25*budget A*(Four.dy I)^2 + (∫ l, a l ∂simplex 2 1)/switchWindow (band (2^z)) := by
  have hp := band_pos (pairGe hz)
  obtain ⟨h₁,h₂⟩ := forward_estimates hm hA ha
  have h := endpoint hm hz hd hk hrat (signed_all ha.basic M) (signed_sym ha.symm M) (budget_nn hA) h₁ h₂
  have hj := (switchWindow_bounds hp (band_limit (pairGe hz))).1
  have hz := switch_defect ha.basic ha.symm ha.positive M hp (by linarith [band_limit (pairGe hz)])
  rw [← hs] at hz
  have hn := (le_div_iff₀ hj).mp (abs_le.mp h).1
  apply le_of_mul_le_mul_right _ hj
  rw [add_mul,div_mul_cancel₀ _ hj.ne']
  linarith only [hz,hn]

theorem joined {G b : ℕ} (hm : 2 ≤ (2:ℕ)^m) (hz : 1 ≤ z)
    (hd : 64*m ≤ 1023) (hk : I ≤ 150) (hrat : 50*z+2*I=64*m) (hA : 0 ≤ A)
    (ha : Completion a M (width (2^m)) 0 A)
    (hs : c [1]*switchWindow (band (2^z)) = switchMoment a (band (2^z)))
    (hc : Completion c M (width (2^m)) (2*band (2^z)) A)
    {w : Word} (hlen : 0 < w.length) (hpos : 0 ∉ w) (ho : Even w.length)
    (hu : Up 2 (grade w:ℝ) G) (hr : w.length ≤ 2^b) (hg : G ≤ 2^b) :
    integralMom c w ≤ 64*(grade w:ℝ)^2*(2^b)^2*budget A*2^13*((band (2^z))^2/width (2^m)) +
      2^25*budget A*(Four.dy I)^2 + (∫ l, a l ∂simplex 2 1)/switchWindow (band (2^z)) := by
  have hw := width_pos hm
  have hp := band_pos (pairGe hz)
  obtain ⟨h₁,h₂⟩ := calibrated hc hA hw (liftWidth hrat hz)
  have hf := signed_all hc.basic M
  have ht := signed_sym hc.symm M
  have hC := mul_nonneg (budget_nn hA) (div_nonneg hp.le hw.le)
  have hd' := Balanced.all hf ht hp hC h₁ h₂ (full_band z)
  have hx : (grade w:ℝ) ≤ 2^G := by simpa only [zpow_natCast] using hu.hi
  have ht' := scale_cap hC hp (show 50*z ≤ 1023 by omega)
  have hh := Coupled.ranked hf ht
    ((mul_nonneg hC hp.le).trans ((show budget A*(band (2^z)/width (2^m))*band (2^z) ≤ 2*(budget A*(band (2^z)/width (2^m)))*band (2^z) by
        linarith only [mul_nonneg hC hp.le]).trans (Balanced.increase hC hp _))) hd' hlen hpos hx hr hg
  rw [← even_moment hc.basic M hlen ho] at hh
  have hcost := (abs_le.mp hh).2.trans (mul_le_mul_of_nonneg_left ht' (by positivity))
  have he := bridge hm hz hd hk hrat hA ha hs
  refine (show integralMom c w ≤ _ from le_trans (le_of_eq (by ring : integralMom c w =
    (integralMom c w - (2*M-c [1])) + (2*M-c [1]))) (add_le_add hcost he)).trans_eq ?_
  ring

#print axioms bridge
#print axioms joined

end EHReflect.Resolution.Margin
