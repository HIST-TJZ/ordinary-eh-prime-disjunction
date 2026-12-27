import EHReflect.ThinForward

/-! Only the forward estimate uses the common width ledger. The strengthened interior estimate is charged separately. -/
noncomputable section
namespace EHReflect.Resolution.Thin
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open ShortShift (prices budgetMax faceMax oddMax fixed_boards otherRows)
open Weighted Separate Leibniz


structure Account (m z I p u w G q a : ℕ) : Prop where
  base : Schedule m z I p u w q
  balanced : G ≤ 2^a
  interior : 94+q+2*G+2*a+64*m ≤ 100*z

variable {m z I p u w G q a i : ℕ}

theorem Account.moment (h : Account m z I p u w G q a) (hg : Up 2 (i:ℝ) G) :
    64*(i:ℝ)^2*(2^a)^2*Completion.budget prices.A*charge*((band (2^z))^2/width (2^m)) +
      4*Completion.budget prices.A*charge^2*(Four.dy I)^2 ≤ Four.dy (q+1) := by
  have hv := (((((up2 64 6 (by norm_num) (by norm_num)).mul (hg.pow 2)).mul ((up2Pow a).pow 2)).mul budgetMax).mul
    Balance.upCharge).mul (((bandHi z).pow 2).div (deep m))
  have hw := (((up2 4 2 (by norm_num) (by norm_num)).mul budgetMax).mul
    (Balance.upCharge.pow 2)).mul ((upDy I).pow 2)
  exact (hv.add hw).le (downDy (q+1)) (by
    have hi := h.interior;have he := h.base.endpoint;norm_num only [Nat.cast_ofNat];omega)


#print axioms Account.moment

end EHReflect.Resolution.Thin
