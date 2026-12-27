import EHReflect.ABudgetFinePhysical
import EHReflect.ThinPoint
import EHReflect.ABudgetHeteroShortFourth

/-! Transfer with the new conditional fourth moment. -/
noncomputable section
namespace EHReflect.Resolution.ABudgetPhysicalNet
open Filter Topology MeasureTheory Limit Arithmetic Finset Set
open scoped ContDiff

open Path Short Moments Leibniz Opposite Support
open ABudget (exactOddCost)
open ABudgetFinePhysical (markCharge fineThirdExactProduct)
open ABudgetHeteroShort (fourth merged scope reserve)
open Thin (scopedRow capped_sum)

variable {β : Type*} {u : Ultrafilter ℕ} {T : Tables β} {δ : ℝ}
    {r : Rates} {m f B : ℕ} {a : Parts → ℝ} {b t τ W : ℝ} {s : Bool}

def oddPriceNet (r : Rates) (m f B : ℕ) (t τ W : ℝ) :=
  faceCost (r.A/width m) t + (6*(τ/width m)^2*r.thirdCost m +
    (W*(markCharge B*(exactOddCost r.A*width f)) + (2/W)*fourth (width m)))

theorem movingExact (he : Evidence u r δ T) (ho : Other u T r b)
    (hm : 2 ≤ m) (hp : 2 ≤ f) (hB : 1≤2^B*width f) (hd' : δ ≤ width f)
    (hτ : 0 < τ) (hτ' : τ ≤ 1/64) (hw : width f ≤ τ) (htm : τ ≤ width m)
    (hb : 0 < b) (hu : b ≤ τ/200) (hW : 0 < W)
    (ht : 0 < t) (ht' : t < 1) (hc : 4*b ≤ t)
    (hsml : ∀ᶠ i in (u : Filter ℕ), (T.forward s i).eval
      ((tiny τ).indicator (Opposite.wide (width m))) ≤ 6*(τ/width m)^2*r.thirdCost m)
    (hr : UpperRanks u (fun i => scopedRow b (T.forward s i)) last first scope 0 reserve)
    (htail : Four.dy ABudgetHeteroShort.cutoff * Tilt.total r.A τ b 32 ≤ 1)
    (ha : FrontData u T r s m a) : (∫ l, a l ∂simplex 2 1) ≤ oddPriceNet r m f B t τ W := by
  obtain ⟨c,hc'⟩ := front_exists he s hp hd'
  have hq := he.front s
  have h₁ := ha.family.exact hq.unit (width_pos hm) (at_three hm) _ (clip_cont t)
  have h₂ := hc'.family.product hq.unit (width_pos hp) (at_three hp)
  have h₃ := ((h₂.const_mul W).add_const
    ((2/W)*fourth (width m))).const_add (6*(τ/width m)^2*r.thirdCost m)
  apply (truncate ha.done.basic ha.family.bounds ht ht').trans
  unfold oddPriceNet
  apply add_le_add_left
  refine le_trans (le_of_tendsto_of_tendsto h₁ h₃ ?_)
    (add_le_add_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (fineThirdExactProduct hp hB hc') hW.le) _) _)
  have hτ₁ : τ ≤ 1 := by linarith only [hτ']
  have hb₁ : b ≤ 1 := by linarith only [hu,hτ']
  filter_upwards [hq.pos,hq.unit 1 one_pos,hsml,merged he ho hτ htm hb hu
      (width_pos hm) (width_one hm) ((width_tiny hm).trans (by norm_num)) s hr htail] with i hi hs hsmall hy
  exact (capped_sum hi hs (width_pos hp) hw hτ₁ ht hb hb₁ hc hW (width m)).trans
    (add_le_add hsmall (add_le_add_left (mul_le_mul_of_nonneg_left hy (by positivity)) _))

#print axioms movingExact

end EHReflect.Resolution.ABudgetPhysicalNet
