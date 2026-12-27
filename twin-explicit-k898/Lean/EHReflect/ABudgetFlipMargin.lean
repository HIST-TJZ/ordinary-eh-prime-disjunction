import EHReflect.ABudgetFlipGap
import EHReflect.ABudgetRateHalfMargin
import EHReflect.OppMoment

/-! Only the normalized coefficient of the unshifted test remains in the limit, up to one extra unit. -/
noncomputable section
namespace EHReflect.Resolution.ABudgetFlip

open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Four
open scoped ContDiff

open Moments SizedLimit Leibniz
open ABudgetRate (curvature totalRate fraction part_pos residual)

open ABudgetRateHalf (error_limit)
variable {ι : Type*} {u : Ultrafilter ι} {S : ι → ℕ}
    {o : Mode} {b D B : ℝ} {k j : ℕ} {g : Parts → ℝ}
variable (p : PowerDomain o b k D g)
include p

theorem margin (he : EHAt (stride (b+o.loss))) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i))
    (hf : ReverseCost j B) (hj : j = 2 ∨ j = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in (u : Filter ι),
      |o.flipMoment (board (S i)) b k j g - dual k (mainPower j (common u S b)) g| ≤
      totalRate (curvature j) B * (Moments.cutoff b o.loss)^(j-1)/b * (∫ t, g t ∂simplex k 1) + ε := by
  let h := Moments.cutoff b o.loss
  let c := dual k (mainPower j (common u S b)) g
  obtain ⟨K,hK⟩ := smooth_cost (reverse_smooth j) (reverse_zero j) 7
  have hv : 0 < fraction B*(2*h) := mul_pos (part_pos _) (mul_pos (by norm_num) p.span)
  have h₁ := (error_limit p he B (show 1 ≤ j by omega)).comp hS
  have h₂ := ((p.flip_signed_limit he hS hX j).sub_const c).abs
  have h₃ := ((drift_limit h).comp hS).mul_const |c|
  have ht := (h₁.add h₂).add h₃
  rw [show dual k (mainPower j (common u S b)) g - c = 0 from sub_self _,abs_zero,
    add_zero,zero_mul,add_zero] at ht
  filter_upwards [hX,hS.eventually p.room,hS.eventually window_eventual,
    hS.eventually (log_gap_zero.eventually (gt_mem_nhds p.span)),
    hS.eventually (log_gap_zero.eventually (gt_mem_nhds hv)),
    hS.eventually Sharp.guardEventually,
    hS.eventually (pre_log_top.eventually (eventually_ge_atTop (132*K))),
    ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))]
    with i hi hr hw hg hv' hg' hk hl
  have hc := p.flip_clamp hj hw.log_pos hg.le
  have hd := cover p hg' hf hj hK hk (hr hi) hv'.le
  have hu := (abs_sub_le _ ((powerTest j h b g).flipObserved o (S i) k {1}) c).trans
    (add_le_add_right hd _)
  exact (hc.distance (drift_nn p.span _) c).trans ((add_le_add_right hu _).trans hl.le)


#print axioms margin

end EHReflect.Resolution.ABudgetFlip
