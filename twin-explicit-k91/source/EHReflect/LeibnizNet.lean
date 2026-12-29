import EHReflect.LeibnizFourth

/-! Transfer rank three at the revised prices between the two widths using only positive rows and estimates already proved for the same ordinary level. -/
noncomputable section
namespace EHReflect.Resolution.Leibniz
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Path Opposite Moments Support

variable {β : Type*} {u : Ultrafilter ℕ} {T : Tables β} {δ : ℝ}
    {r : Rates} {m p : ℕ} {a : Parts → ℝ} {b t τ W : ℝ} {s : Bool}

def bill (r : Rates) (m p : ℕ) (t τ b W : ℝ) :=
  (1/t)*(6*(τ/width m)^2*r.thirdCost m + W*(charge*(oddCost r.A*width p))) +
    (48/W)*major r.A (width m) b

def net (r : Rates) (m p : ℕ) (t τ b W : ℝ) :=
  faceCost (r.A/width m) t + bill r m p t τ b W

theorem improvedTransfer (he : Evidence u r δ T) (ho : Other u T r b)
    (hm : 2 ≤ m) (hp : 2 ≤ p) (hD : Depth p) (hd' : δ ≤ width p)
    (hτ : 0 < τ) (hτ' : τ ≤ 1/64) (hw : width p ≤ τ) (htm : τ ≤ width m)
    (hb : 0 < b) (hu : b ≤ τ/200) (hW : 0 < W)
    (ht : 0 < t) (ht' : t < 1) (hc : 4*b ≤ t)
    (ha : FrontData u T r s m a) : (∫ l, a l ∂simplex 2 1) ≤ net r m p t τ b W := by
  obtain ⟨c,hc'⟩ := front_exists he s hp hd'
  have hq := he.front s
  have h₁ := ha.family.exact hq.unit (width_pos hm) (at_three hm) _ (clip_cont t)
  have h₂ := hc'.family.product hq.unit (width_pos hp) (at_three hp)
  have h₃ := (((h₂.const_mul W).const_add
    (6*(τ/width m)^2*r.thirdCost m)).const_mul (1/t)).add_const
      ((48/W)*major r.A (width m) b)
  apply (truncate ha.done.basic ha.family.bounds ht ht').trans
  unfold net bill
  apply add_le_add_left
  refine le_trans (le_of_tendsto_of_tendsto h₁ h₃ ?_)
    (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left (Balance.fineThird hD hp hc') hW.le) _) (by positivity)) _)
  have hτ₁ : τ ≤ 1 := by linarith only [hτ']
  have hb₁ : b ≤ 1 := by linarith only [hu,hτ']
  filter_upwards [hq.pos,hq.unit 1 one_pos,he.smallThird (hd'.trans (hw.trans hτ'))
    s m (at_step hm) τ hτ hτ',fourthUpper he ho hτ htm hb hu
      (width_pos hm) (width_one hm) s] with i hi hs hsmall hy
  exact (Support.sum hi hs (width_pos hp) hw hτ₁ ht hb hb₁ hc hW (width m)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right hsmall _) (by positivity))
      (mul_le_mul_of_nonneg_left hy (by positivity)))

#print axioms improvedTransfer

end EHReflect.Resolution.Leibniz
