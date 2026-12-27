import EHReflect.RadiusEvent
import EHReflect.RadiusResidual

/-! Projected polynomial and residual are bounded on the very same weighted cutoff. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate Coupling

variable {p m z I G q L r a j k J : ℕ} {β : Type*} {v : Ultrafilter ℕ}
    {T : Tables β} {F : ℝ → ℝ} {ρ : ℝ}

theorem Mesh.square (h : Mesh m z I G q L r a j)
    (he : Evidence v numericRates (rad (posIndex p)) T)
    (ho : Together v T m z G q a)
    (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1) (s : Bool) (hF : Regular F) (hc₂ : Bend F 8192)
    (hf : Jet (Icc 0 1) 9 (2^(9*(j+4)+74)) F)
    (ht : UpperRanks v (T.switched (2^z)) (choice s) (choice (!s))
      (ρ/400) (2*band (2^z)) Sharp.allowance) :
    ∀ᶠ i in (v : Filter ℕ),
      multiplier * (T.switched (2^z) i).eval (chargeCut ρ r (2^L) (choice s) F) ≤ 1/16 := by
  have hm := pairGe h.bulk
  obtain ⟨c,hc⟩ := ho s
  have hp := he.rear s _ (at_step (pairGe h.window))
  have hb := roughBand hρ h.rough
  have h₀ : width (2^m) ≤ ρ := by
    linarith only [liftWidth h.ratio h.window,hb,hρ.pos]
  have hx := Grid.rem_jet h.order hf h.close
  have hsl : Grid.Slope F 8 := ⟨hf.next.1,fun x _ => hF.slope x⟩
  have hg : Continuous (Grid.main (2^L) F) := hf.cont.sub hx.cont
  have h₁ := h.main_event he hc hsl hc₂ hg
  have h₂ := residual_event hρ hρ' ht hp.unit hp.pos (choice_facing s)
    (mul_pos (by norm_num) (band_pos (pairGe h.window))) hb hx
  filter_upwards [hp.pos,hp.unit (1/2) (by norm_num),h₁,h₂] with i hi hs ha hr
  exact budget ((row_cover (choice_facing s) hρ hρ' (width_pos hm) h₀ h.bits hi hs
    (show 0 < (2:ℕ)^L by positivity) F).trans (add_le_add ha (mul_le_mul_of_nonneg_left hr (by positivity))))

#print axioms Mesh.square

end EHReflect.Resolution.Radius
