import EHReflect.K497SplitRateBand
import EHReflect.ShortSlide

/-! At a fixed width a small translation contributes with its actual interval length. The fixed price is used only on the unshifted profile. -/
noncomputable section
namespace EHReflect.Resolution.K497Integration.Rate
open ShortShift (relative localized_variation)
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Four
open scoped ContDiff

open Moments SizedLimit Leibniz
open ABudgetRate15Base (fraction part_pos part_paid curvature reverse_low)

def totalRate_split (B : ℝ) := lead/2+fraction B*envelopeRate B shieldCost
def residual_split (B : ℝ) := (scale⁻¹*B^2+scale)/2 + fraction B*(B^2+1)
def bill_split (o : Mode) (X k : ℕ) (δ b r D B : ℝ) (f : Parts → ℝ) :=
  o.ratio X * ((totalRate_split B/r/b)*probe X k f) + D*residual_split B*Test.totalError δ k X

variable {o : Mode} {X k : ℕ} {δ b r D B : ℝ} {f : Parts → ℝ} {F : ℝ → ℝ}

theorem partial_pay_split (h : AbsRoom o X k δ b r D f) (hC : Guard X shieldRate)
    (hc : ContDiff ℝ ∞ F) (hf : ShortProfile B r r F)
    (hd : ∀ t : ℝ, 0 ≤ t → ShortProfile B r r (slide (deriv F) t))
    (hslots : ∀ a : ℝ, ∀ p∈points X a, Test.norm X ((boost X a r F).slot p)≤(if p=1 then 3000 else 16000)/r)
    (hmass : ∀ a : ℝ, 0<a → a≤1 → (∑ p∈points X a,(1/(p:ℝ))*Arithmetic.pulse X a p)≤151/100) (hg : Real.log 3 / Real.log X ≤ fraction B*r) :
    o.charge X k (movedPay X r b f F) ≤ 2 * bill_split o X k δ b r D B f := by
  have he := part_pos B
  have hh := add_le_add (fixed_profile_split h hC hf hslots hmass)
    (mul_le_mul_of_nonneg_left (relative h hc hd he) he.le)
  rw [← Mode.charge_mul,← Mode.charge_add] at hh
  have hn := stat_nn_split h B
  have hr := mul_nonneg he.le (h.cost_nn shieldBound B)
  have ht : bill_split o X k δ b r D B f =
      stat_split o X k δ b r D B f/2 + fraction B * envelopeCost o X k δ b r D B shieldCost f := by
    unfold bill_split stat_split envelopeCost totalRate_split residual_split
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

theorem totalRate_lt_split (B : ℝ) : totalRate_split B<650 := by
  unfold totalRate_split
  linarith only [rate_strict,part_paid B]

#print axioms partial_pay_split
#print axioms totalRate_lt_split

end EHReflect.Resolution.K497Integration.Rate
