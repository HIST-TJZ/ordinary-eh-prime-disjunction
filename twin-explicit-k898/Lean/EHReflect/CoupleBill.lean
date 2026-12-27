import EHReflect.CoupleSwitch

/-! Only the forward estimate uses the common width ledger. The strengthened interior estimate is charged separately. -/
noncomputable section
namespace EHReflect.Resolution.Coupling
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate Leibniz Contraction


structure Account (m z I p t u w G q a : ℕ) : Prop where
  base : Book m z I p t u w 0 q
  balanced : G ≤ 2^a
  interior : 305+q+2*G+2*a+64*m ≤ 100*z

variable {m z I p t u w G q a i : ℕ}

theorem Account.moment (h : Account m z I p t u w G q a) (hg : Up 2 (i:ℝ) G) :
    64*(i:ℝ)^2*(2^a)^2*Completion.budget newRates.A*charge*((band (2^z))^2/width (2^m)) +
      4*Completion.budget newRates.A*charge^2*(Four.dy I)^2 ≤ Four.dy (q+1) := by
  have hv := (((((up2 64 6 (by norm_num) (by norm_num)).mul (hg.pow 2)).mul ((up2Pow a).pow 2)).mul budgetHi).mul
    Balance.upCharge).mul (((bandHi z).pow 2).div (deep m))
  have hw := (((up2 4 2 (by norm_num) (by norm_num)).mul budgetHi).mul
    (Balance.upCharge.pow 2)).mul ((upDy I).pow 2)
  exact (hv.add hw).le (downDy (q+1)) (by
    have hi := h.interior;have he := h.base.endpoint;norm_num only [Nat.cast_ofNat];omega)


#print axioms Account.moment

end EHReflect.Resolution.Coupling
