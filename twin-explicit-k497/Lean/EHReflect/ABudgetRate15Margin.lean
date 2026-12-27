import EHReflect.ABudgetRate15Gap

/-! Only the normalized coefficient of the unshifted test remains in the limit, up to one extra unit. -/
noncomputable section
namespace EHReflect.Resolution.ABudgetRate15

open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Four
open scoped ContDiff

open Moments SizedLimit Leibniz
open ABudgetRate15Base (curvature fraction part_pos part_paid reverse_low leadingRate scale shieldRate)

theorem error_rate_half {h b E m : ℝ} (hh : 0<h) (hb : 0<b) (hj : 1≤j) :
    h^j*(2*(E/(2*h)/b*m)) = E*h^(j-1)/b*m := by
  have ht : h^j=h^(j-1)*h := by rw [← pow_succ,Nat.sub_add_cancel hj]
  rw [ht]
  field_simp
  ring

variable {ι : Type*} {u : Ultrafilter ι} {S : ι → ℕ}
    {o : Mode} {b D B : ℝ} {k j : ℕ} {g : Parts → ℝ}
variable (p : PowerDomain o b k D g)
include p

theorem error_limit (he : EHAt (stride (b+o.loss))) (B : ℝ) (hj : 1 ≤ j) :
    Tendsto (power_bill o k j b D B (curvature j) g) atTop (𝓝 (totalRate (curvature j) B *
      (Moments.cutoff b o.loss)^(j-1)/b * (∫ t, g t ∂simplex k 1))) := by
  let h := Moments.cutoff b o.loss
  have ht := (p.mode.ratio_limit_at_level he).mul
    ((top_limit_at_level he k p.cont p.face).const_mul (totalRate (curvature j) B / (2*h) / b))
  have hu := (Test.totalRapid_at_level he k).to_zero.const_mul (D*ABudgetRate15.residual B)
  have hv := ((ht.add hu).const_mul 2).const_mul (h^j)
  rw [mul_zero,add_zero,one_mul,error_rate_half (h:=h) p.span p.pos hj] at hv
  exact hv

theorem margin (he : EHAt (stride (b+o.loss))) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i))
    (hf : ReverseCost j B) (hj : j = 2 ∨ j = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in (u : Filter ι),
      |o.moment (board (S i)) b k j g - dual k (mainPower j (common u S b)) g| ≤
      totalRate (curvature j) B * (Moments.cutoff b o.loss)^(j-1)/b * (∫ t, g t ∂simplex k 1) + ε := by
  let h := Moments.cutoff b o.loss
  let c := dual k (mainPower j (common u S b)) g
  obtain ⟨K,hK⟩ := smooth_cost (reverse_smooth j) (reverse_zero j) 7
  have hv : 0 < fraction B*(2*h) := mul_pos (part_pos _) (mul_pos (by norm_num) p.span)
  have hh : ∀ᶠ X : ℕ in atTop, 1+Real.log (pre X)≤(2*h)*Real.log X := by
    filter_upwards [pre_ratio.eventually (gt_mem_nhds p.span),
      log_top.eventually (eventually_ge_atTop (1/h)),window_eventual] with X he hX hw
    have h₀ := (div_lt_iff₀ hw.log_pos).mp he
    have h₁ := (div_le_iff₀ p.span).mp hX
    linarith only [h₀,h₁]
  have h₁ := (error_limit p he B (show 1 ≤ j by omega)).comp hS
  have h₂ := ((p.signed_limit_at_level he hS hX j).sub_const c).abs
  have h₃ := ((drift_limit h).comp hS).mul_const |c|
  have ht := (h₁.add h₂).add h₃
  rw [show dual k (mainPower j (common u S b)) g - c = 0 from sub_self _,abs_zero,
    add_zero,zero_mul,add_zero] at ht
  filter_upwards [hX,hS.eventually p.room,hS.eventually window_eventual,
    hS.eventually (log_gap_zero.eventually (gt_mem_nhds p.span)),
    hS.eventually (log_gap_zero.eventually (gt_mem_nhds hv)),
    hS.eventually Sharp.guardEventually,
    hS.eventually (pre_log_top.eventually (eventually_ge_atTop (132*K))),
    hS.eventually (pre_log_top.eventually (eventually_ge_atTop 32)),hS.eventually hh,
    ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))]
    with i hi hr hw hg hv' hg' hk hlog hrough hl
  have hc := p.clamp hj hw.log_pos hg.le
  have hd := cover p hg' hf hj hK hrough hlog hk (hr hi) hv'.le
  have hu := (abs_sub_le _ ((powerTest j h b g).observed o (S i) k {1}) c).trans
    (add_le_add_right hd _)
  exact (hc.distance (drift_nn p.span _) c).trans ((add_le_add_right hu _).trans hl.le)


#print axioms error_limit
#print axioms margin

end EHReflect.Resolution.ABudgetRate15
