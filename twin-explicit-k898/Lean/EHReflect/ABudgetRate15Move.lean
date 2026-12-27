import EHReflect.ABudgetRate15Static
import EHReflect.ShortSlide

/-! At a fixed width a small translation contributes with its actual interval length. The fixed price is used only on the unshifted profile. -/
noncomputable section
namespace EHReflect.Resolution.ABudgetRate15
open ShortShift (relative localized_variation)
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Four
open scoped ContDiff

open Moments SizedLimit Leibniz
open ABudgetRate15Base (stat stat_nn scale leadingRate shieldRate fraction part_pos part_paid curvature reverse_low)

def totalRate (L B : ℝ) := leadingRate L/2+fraction B*envelopeRate B shieldCost
def residual (B : ℝ) := (scale⁻¹*B^2+scale)/2 + fraction B*(B^2+1)
def bill (o : Mode) (X k : ℕ) (δ b r D B L : ℝ) (f : Parts → ℝ) :=
  o.ratio X * ((totalRate L B/r/b)*probe X k f) + D*residual B*Test.totalError δ k X

variable {o : Mode} {X k : ℕ} {δ b r D B L K : ℝ} {f : Parts → ℝ} {F : ℝ → ℝ}

theorem partial_pay (h : AbsRoom o X k δ b r D f) (hC : Guard X shieldRate)
    (hc : ContDiff ℝ ∞ F) (hf : ShortProfile B r r F)
    (hd : ∀ t : ℝ, 0 ≤ t → ShortProfile B r r (slide (deriv F) t))
    (hk : SmoothCost 7 K F) (hl : SmoothCost 2 L F)
    (hrough : 1+Real.log (pre X)≤r*Real.log X) (hlog : 32≤Real.log (pre X)) (hv : 132*K ≤ Real.log (pre X)) (hg : Real.log 3 / Real.log X ≤ fraction B*r) :
    o.charge X k (movedPay X r b f F) ≤ 2 * bill o X k δ b r D B L f := by
  have he := part_pos B
  have hh := add_le_add (fixed_profile h hC hf hk hl hrough hlog hv)
    (mul_le_mul_of_nonneg_left (relative h hc hd he) he.le)
  rw [← Mode.charge_mul,← Mode.charge_add] at hh
  have hn := stat_nn h B L
  have hr := mul_nonneg he.le (h.cost_nn shieldBound B)
  have ht : bill o X k δ b r D B L f =
      stat o X k δ b r D B L f/2 + fraction B * envelopeCost o X k δ b r D B shieldCost f := by
    unfold bill stat envelopeCost totalRate residual
    ring
  rw [ht]
  refine le_trans ?_ (hh.trans (by linarith only [hn,hr]))
  apply h.stage.allowed.charge_mono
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

end EHReflect.Resolution.ABudgetRate15
