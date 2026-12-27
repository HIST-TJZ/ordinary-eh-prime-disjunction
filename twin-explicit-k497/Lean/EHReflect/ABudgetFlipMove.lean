import EHReflect.ABudgetFlipStatic
import EHReflect.OppMove
import EHReflect.ABudgetRateMove
import EHReflect.ShortSlide

/-! At a fixed width a small translation contributes with its actual interval length. The fixed price is used only on the unshifted profile. -/
noncomputable section
namespace EHReflect.Resolution.ABudgetFlip
open ShortShift (localized_variation)
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Four
open scoped ContDiff

open Moments SizedLimit Leibniz

open ABudgetRate (residual bill stat stat_nn fraction part_pos shieldRate totalRate)

variable {F : ℝ → ℝ} {e : ℝ}
variable {o : Mode} {X k : ℕ} {δ b r D B : ℝ} {f : Parts → ℝ}

theorem relative (h : AbsRoom o X k δ b r D f)
    (hc : ContDiff ℝ ∞ F)
    (hd : ∀ t : ℝ, 0 ≤ t → ShortProfile B r r (slide (deriv F) t))
    (he : 0 < e) :
    o.flipCharge X k (fun x T Z => ∫ t in (0:ℝ)..1,
      absolutePay X r b f (slide (deriv F) (e*t)) x T Z) ≤
        2 * envelopeCost o X k δ b r D B Leibniz.shieldCost f := by
  have hg := (contDiff_infty_iff_deriv.mp hc).2
  have hi := o.flip_charge_integral X k (F:=fun t => absolutePay X r b f (slide (deriv F) (e*t)))
    (fun x T Z => continuous_const.mul
      (((slide_cont hg X T r).comp (continuous_const.mul continuous_id')).abs.mul continuous_const))
  exact hi.bound fun t ht _ => h.flip_absolute Leibniz.shieldBound (hd _ (mul_nonneg he.le ht))


#print axioms relative

variable {o : Mode} {X k : ℕ} {δ b r D B L K : ℝ} {f : Parts → ℝ} {F : ℝ → ℝ}

theorem partial_pay (h : AbsRoom o X k δ b r D f) (hC : Guard X shieldRate)
    (hc : ContDiff ℝ ∞ F) (hf : ShortProfile B r r F)
    (hd : ∀ t : ℝ, 0 ≤ t → ShortProfile B r r (slide (deriv F) t))
    (hk : SmoothCost 7 K F) (hl : SmoothCost 2 L F)
    (hv : 132*K ≤ Real.log (pre X)) (hg : Real.log 3 / Real.log X ≤ fraction B*r) :
    o.flipCharge X k (movedPay X r b f F) ≤ 2 * bill o X k δ b r D B L f := by
  have he := part_pos B
  have hh := add_le_add (fixed_profile h hC hf hk hl hv)
    (mul_le_mul_of_nonneg_left (relative h hc hd he) he.le)
  rw [← Mode.flip_charge_mul,← Mode.flip_charge_add] at hh
  have hn := stat_nn h B L
  have hr := mul_nonneg he.le (h.cost_nn shieldBound B)
  have ht : bill o X k δ b r D B L f =
      stat o X k δ b r D B L f + fraction B * envelopeCost o X k δ b r D B shieldCost f := by
    unfold ABudgetRate.bill stat envelopeCost ABudgetRate.totalRate ABudgetRate.residual
    ring
  rw [ht]
  refine le_trans ?_ (hh.trans (by linarith only [hn,hr]))
  apply h.stage.allowed.flip_charge_mono
  intro x T Z hx _ _
  have ha := div_nonneg (sub_nonneg.mpr hx.lower) hf.pos.le
  have ha' := (div_le_iff₀ hf.pos).mpr (hx.gap.trans hg)
  have hu := localized_variation hc X T r ha ha' he
  have hz : 0 ≤ shieldAt X b Z := shield_nn _ _ _
  simp only [movedPay,absolutePay,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hz)
    (h.prefix_ok.nonneg _)).trans_eq (by ring)

#print axioms partial_pay

end EHReflect.Resolution.ABudgetFlip
