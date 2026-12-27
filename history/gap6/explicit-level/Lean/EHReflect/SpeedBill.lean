import EHReflect.SpeedSplit
import EHReflect.SpeedOdd

/-! Polynomial transfer with the actual fourth moment at the original coarse width. -/
noncomputable section
namespace EHReflect.Resolution.Speed
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

variable {β : Type*} {u : Ultrafilter ℕ} {T : Tables β} {δ : ℝ}
    {r : Rates} {m p : ℕ} {a : Parts → ℝ} {b t τ W : ℝ} {s : Bool}

def bill (r : Rates) (m p : ℕ) (τ b W : ℝ) :=
  6*(τ/width m)^2*r.thirdCost m + (4*b)*(r.A/width m+1) + W*(oddCost r.A*rad p^32) +
    (384/W)*envelope r.A (width m) b

theorem payThird (he : Evidence u r δ T) (ho : Other u T r b)
    (hm : 2 ≤ m) (hp : 2 ≤ p) (hd : δ ≤ width m) (hd' : δ ≤ width p)
    (hτ : 0 < τ) (hτ' : τ ≤ 1/64) (hw : width p ≤ τ)
    (hb : 0 < b) (hu : b ≤ τ/200) (hW : 0 < W)
    (ha : FrontData u T r s m a) : productMass a 2 ≤ bill r m p τ b W := by
  obtain ⟨c,hc⟩ := front_exists he s hp hd'
  have hq := he.front s
  have h₁ := ha.family.product hq.unit (width_pos hm) (at_three hm)
  have h₂ := hc.family.product hq.unit (width_pos hp) (at_three hp)
  have h₃ := ((h₂.const_mul W).const_add
    (6*(τ/width m)^2*r.thirdCost m + (4*b)*(r.A/width m+1))).add_const
      ((384/W)*envelope r.A (width m) b)
  refine le_trans (le_of_tendsto_of_tendsto h₁ h₃ ?_)
    (add_le_add_right (add_le_add_left
      (mul_le_mul_of_nonneg_left (fineThird hp hc) hW.le) _) _)
  have hτ₁ : τ ≤ 1 := by linarith only [hτ']
  have hb₁ : b ≤ 1 := by linarith only [hu,hτ']
  filter_upwards [hq.pos,hq.unit 1 one_pos,he.smallThird (hd'.trans (hw.trans hτ'))
    s m (at_step hm) τ hτ hτ',frontWide he hm hd s,
    fourthUpper he ho hτ hτ₁ hb hu (width_pos hm) (width_one hm) s] with i hi hs ht hx hy
  exact (sumThird hi hs (width_pos hp) hw hτ₁ hb hb₁ hW (width m)).trans
    (add_le_add (add_le_add_right
      (add_le_add ht (mul_le_mul_of_nonneg_left hx (by positivity))) _)
      (mul_le_mul_of_nonneg_left hy (by positivity)))

def plain (r : Rates) (m p : ℕ) (t τ b W : ℝ) :=
  r.A/width m*(3*t) + (t^3)⁻¹ * bill r m p τ b W

theorem payPlain (he : Evidence u r δ T) (ho : Other u T r b)
    (hm : 2 ≤ m) (hp : 2 ≤ p) (hd : δ ≤ width m) (hd' : δ ≤ width p)
    (hτ : 0 < τ) (hτ' : τ ≤ 1/64) (hw : width p ≤ τ)
    (hb : 0 < b) (hu : b ≤ τ/200) (hW : 0 < W)
    (ht : 0 < t) (ht' : t ≤ 1)
    (ha : FrontData u T r s m a) : (∫ l, a l ∂simplex 2 1) ≤ plain r m p t τ b W := by
  exact (third_unweight ha.done.basic ha.done.positive
    (Eventually.of_forall fun l => (ha.family.bounds l).2)
    (div_nonneg r.nn (width_pos hm).le) ht ht').trans
    (add_le_add_left (mul_le_mul_of_nonneg_left
      (payThird he ho hm hp hd hd' hτ hτ' hw hb hu hW ha) (by positivity)) _)

#print axioms payThird
#print axioms payPlain

end EHReflect.Resolution.Speed
