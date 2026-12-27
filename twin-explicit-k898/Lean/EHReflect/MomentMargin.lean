import EHReflect.MomentGap
import EHReflect.MomentClamp

/-! Combine the signed calculation, the absolute complementary
bound and the change in the polynomial centre. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Filter Topology Moments MeasureTheory

variable {ι : Type*} {u : Ultrafilter ι} {S : ι → ℕ}
    {o : Mode} {b D B C : ℝ} {X k j : ℕ} {g : Parts → ℝ}

theorem error_rate {h b E m : ℝ} (hh : 0 < h) (hb : 0 < b) (hj : 1 ≤ j) :
    h^j * (4 * (E/(2*h)/b * m)) = 2*E * h^(j-1)/b * m := by
  have ht : h^j = h^(j-1)*h := by rw [← pow_succ,Nat.sub_add_cancel hj]
  rw [ht]
  field_simp
  ring

namespace PowerDomain

variable (p : PowerDomain o b k D g)
include p

theorem error_limit (he : OrdinaryEH) (B C : ℝ) (hj : 1 ≤ j) :
    Tendsto (errorPower o k j b D B C g) atTop (𝓝 (2*envelopeRate B C *
      (cutoff b o.loss)^(j-1)/b * (∫ t, g t ∂simplex k 1))) := by
  let h := cutoff b o.loss
  have ht := (p.mode.ratio_limit he).mul
    ((top_limit he k p.cont p.face).const_mul (envelopeRate B C / (2*h) / b))
  have hu := (Test.totalRapid he (b+o.loss) k).to_zero.const_mul (D*(B^2+1))
  have hv := ((ht.add hu).const_mul 4).const_mul (h^j)
  rw [mul_zero,add_zero,one_mul,error_rate (h:=h) p.span p.pos hj] at hv
  exact hv

theorem margin (he : OrdinaryEH) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i))
    (hC : ShieldBound C) (hf : ReverseCost j B) (hj : j = 2 ∨ j = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in (u : Filter ι),
      |o.moment (board (S i)) b k j g - dual k (mainPower j (common u S b)) g| ≤
      2*envelopeRate B C * (cutoff b o.loss)^(j-1)/b * (∫ t, g t ∂simplex k 1) + ε := by
  let h := cutoff b o.loss
  let c := dual k (mainPower j (common u S b)) g
  have h₁ := (p.error_limit he B C (show 1 ≤ j by omega)).comp hS
  have h₂ := ((p.signed_limit he hS hX j).sub_const c).abs
  have h₃ := ((drift_limit h).comp hS).mul_const |c|
  have ht := (h₁.add h₂).add h₃
  rw [show dual k (mainPower j (common u S b)) g - c = 0 from sub_self _,abs_zero,
    add_zero,zero_mul,add_zero] at ht
  filter_upwards [hX,hS.eventually p.room,hS.eventually window_eventual,
    hS.eventually (log_gap_zero.eventually (gt_mem_nhds p.span)),
    ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))]
    with i hi hr hw hg hl
  have hc := p.clamp hj hw.log_pos hg.le
  have hd := p.completion hC hf (hr hi) hg.le
  have hu := (abs_sub_le _ ((powerTest j h b g).observed o (S i) k {1}) c).trans
    (add_le_add_right hd _)
  exact (hc.distance (drift_nn p.span _) c).trans ((add_le_add_right hu _).trans hl.le)

#print axioms margin
end PowerDomain
end EHReflect.Arithmetic
