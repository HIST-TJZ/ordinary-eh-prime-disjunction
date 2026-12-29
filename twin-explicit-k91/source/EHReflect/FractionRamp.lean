import EHReflect.FractionEnvelope

/-! Integrate the two endpoint envelopes by an elementary primitive. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

variable {ε : ℝ}

theorem rampInt (he : 0 < ε) : IntervalIntegrable (ramp ε) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  refine continuousOn_const.div ((continuousOn_const.add (continuousOn_id' _)).pow 2) ?_
  intro x hx
  exact pow_ne_zero _ (add_pos_of_pos_of_nonneg he hx.1).ne'

theorem rampCost (he : 0 < ε) : (∫ x in (0:ℝ)..1, ramp ε x) ≤ 18*ε^2 := by
  let P := fun x => (-18*ε^3)/(ε+x)
  have hd (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) : HasDerivAt P (ramp ε x) x := by
    rw [Set.uIcc_of_le zero_le_one] at hx
    have ha := (hasDerivAt_const x (-18*ε^3)).div
      ((hasDerivAt_id' x).const_add ε) (add_pos_of_pos_of_nonneg he hx.1).ne'
    convert ha using 1
    unfold ramp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (rampInt he)]
  have h₀ : P 0 = -(18*ε^2) := by unfold P;field_simp;ring
  have h₁ : P 1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) (by positivity)
  linarith only [h₀,h₁]

theorem envelopeInt (he : 0 < ε) : IntervalIntegrable (envelope ε) volume 0 1 := by
  have hh := ((rampInt he).comp_sub_left 1).symm
  rw [sub_self,sub_zero] at hh
  exact (rampInt he).add hh

theorem envelopeCost (he : 0 < ε) : (∫ x in (0:ℝ)..1, envelope ε x) ≤ 36*ε^2 := by
  have hh := ((rampInt he).comp_sub_left 1).symm
  rw [sub_self,sub_zero] at hh
  unfold envelope
  rw [intervalIntegral.integral_add (rampInt he) hh,
    intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
  linarith only [rampCost he]

#print axioms rampInt
#print axioms rampCost
#print axioms envelopeInt
#print axioms envelopeCost
end EHReflect.Fractional
