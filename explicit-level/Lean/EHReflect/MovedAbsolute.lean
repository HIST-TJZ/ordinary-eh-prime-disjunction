import EHReflect.ChargeIntegral
import EHReflect.SlideVariation
import EHReflect.PowerShift

/-! The only variable left in the estimate for the complementary
power is a scalar shift. It may depend arbitrarily on the actual
integer, provided the bound is uniform on the given row. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Filter Topology MeasureTheory
open scoped ContDiff

def movedPay (X : ℕ) (r b : ℝ) (f : Parts → ℝ) (F : ℝ → ℝ) : Payoff :=
  fun x T Z => absolutePay X r b f
    (slide F ((1-x.sum-part (Real.log X) T)/r)) x T Z

variable {o : Mode} {X k : ℕ} {δ b r D B C : ℝ} {f : Parts → ℝ} {F : ℝ → ℝ}

theorem AbsRoom.variation (h : AbsRoom o X k δ b r D f) (hC : ShieldBound C)
    (hc : ContDiff ℝ ∞ F)
    (hd : ∀ t : ℝ, 0 ≤ t → ShortProfile B r r (slide (deriv F) t)) :
    o.charge X k (fun x T Z => ∫ t in (0:ℝ)..1,
      absolutePay X r b f (slide (deriv F) t) x T Z) ≤
        2 * envelopeCost o X k δ b r D B C f := by
  have hg := (contDiff_infty_iff_deriv.mp hc).2
  have hi := o.charge_integral X k (F:=fun t => absolutePay X r b f (slide (deriv F) t))
    (fun x T Z => continuous_const.mul
      ((slide_cont hg X T r).abs.mul continuous_const))
  exact hi.bound fun t ht _ => h.absolute hC (hd t ht)

theorem AbsRoom.moving (h : AbsRoom o X k δ b r D f) (hC : ShieldBound C)
    (hc : ContDiff ℝ ∞ F) (hf : ShortProfile B r r F)
    (hd : ∀ t : ℝ, 0 ≤ t → ShortProfile B r r (slide (deriv F) t))
    (hg : Real.log 3 / Real.log X ≤ r) :
    o.charge X k (movedPay X r b f F) ≤ 4 * envelopeCost o X k δ b r D B C f := by
  have hh := add_le_add (h.absolute hC hf) (h.variation hC hc hd)
  rw [← Mode.charge_add] at hh
  refine le_trans ?_ (hh.trans_eq (by ring))
  apply h.stage.allowed.charge_mono
  intro x T Z hx _ _
  have ha := div_nonneg (sub_nonneg.mpr hx.lower) hf.pos.le
  have ha' := (div_le_one hf.pos).mpr (hx.gap.trans hg)
  have ht := slide_variation hc X T r ha ha'
  have hz : 0 ≤ shieldAt X b Z := shield_nn _ _ _
  simp only [movedPay,absolutePay,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const,← mul_add,← add_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hz)
    (h.prefix_ok.nonneg _)

theorem Mode.Allowed.charge_error (ho : o.Allowed) {F G H : Payoff}
    (h : ∀ x T Z, PrefixRoom X k x T → ResidualInt X T → RealColumn X Z →
      |F x T Z - G x T Z| ≤ H x T Z) :
    |o.charge X k F - o.charge X k G| ≤ o.charge X k H := by
  apply abs_le.mpr
  constructor
  · have hh : o.charge X k G ≤ o.charge X k (fun x T Z => F x T Z + H x T Z) := by
      apply ho.charge_mono
      intro x T Z hx ht hz
      linarith only [(abs_le.mp (h x T Z hx ht hz)).1]
    rw [Mode.charge_add] at hh
    linarith
  · apply sub_le_iff_le_add'.mpr
    rw [← Mode.charge_add]
    exact ho.charge_mono fun x T Z hx ht hz =>
      sub_le_iff_le_add'.mp (abs_le.mp (h x T Z hx ht hz)).2

#print axioms AbsRoom.moving
#print axioms Mode.Allowed.charge_error
end EHReflect.Arithmetic
