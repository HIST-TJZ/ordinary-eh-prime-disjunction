import EHReflect.RadiusRemainder
import EHReflect.RadiusPay
import EHReflect.RadiusSquare

/-! Apply the two price estimates in both orientations of the same reflected row. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Separate Weighted Four Mirror

variable {p m z I G q L r a j k J : ℕ} {β : Type*} {v : Ultrafilter ℕ}
    {T : Tables β} {F : ℝ → ℝ} {ρ : ℝ}

theorem payFee (h : Mesh m z I G q L r a j)
    (he : Evidence v numericRates (rad (posIndex p)) T)
    (ho : Coupling.Together v T m z G q a)
    (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1) (s : Bool) (hF : Regular F) (hc₂ : Bend F 8192)
    (hf : Jet (Icc 0 1) 9 (2^(9*(j+4)+74)) F)
    (ht : UpperRanks v (T.switched (2^z)) (choice s) (choice (!s))
      (ρ/400) (2*band (2^z)) Sharp.allowance)
    (hs : ∀ i ∈ range (L+1), UpperRanks v (T.switched (2^z)) (choice s) (choice (!s))
      (guard i) (2*band (2^z)) Sharp.allowance) :
    ∀ᶠ i in (v : Filter ℕ),
      (T.switched (2^z) i).eval (Radius.fee ρ r L (choice s) (choice (!s)) F) ≤ 1/8 := by
  have hm := pairGe h.window
  have hh := he.rear s _ (at_step hm)
  have hp := h.square he ho hρ hρ' s hF hc₂ hf ht
  have hy := h.partner_control hF hh.unit hh.pos (choice_facing s) hρ hρ' hs
  filter_upwards [hp,hy] with i h₁ h₂
  rw [Radius.fee,Row.add,Row.smul,Row.smul]
  exact (add_le_add h₁ h₂).trans (by norm_num)

theorem retain (h : Mesh m z I G q L r a j)
    (he : Evidence v numericRates (rad (posIndex p)) T)
    (ho : Coupling.Together v T m z G q a)
    (hleft : Bend (sym j) 8192) (hright : Bend (approximant k) 8192)
    (hk : k ≤ j) (hρ : Down 2 (gap j k J) (-L))
    (htop : ∀ s, UpperRanks v (T.switched (2^z)) (choice s) (choice (!s))
      (gap j k J/400) (2*band (2^z)) Sharp.allowance)
    (hguard : ∀ s, ∀ i ∈ range (L+1), UpperRanks v (T.switched (2^z)) (choice s) (choice (!s))
      (guard i) (2*band (2^z)) Sharp.allowance)
    (hz : Tendsto (fun i => (T.switched (2^z) i).eval (blend j k)) v (𝓝 1))
    (hsym : ∀ᶠ i in (v : Filter ℕ), (T.switched (2^z) i).eval (Mirror.small j k J) ≤ 3/16) :
    ∀ᶠ i in (v : Filter ℕ),
      5/16 ≤ (trim (gap j k J) (T.switched (2^z) i)).eval (blend j k) := by
  have hm := pairGe h.window
  have hb := roughBand hρ h.rough
  have hx := Sharp.highNumeric hρ h.high
  have hp := (he.rear false _ (at_step hm)).pos
  have hρ' := (gap_range j k J).2.le
  have h₁ := payFee h he ho hρ hρ' false (leftRegular j) hleft (Grid.mirror_jet j)
    (htop false) (hguard false)
  have hjet := (Grid.approx_jet k).mono (subset_refl _) (pow_le_pow_right₀
    (by norm_num : (1:ℝ) ≤ 2) (by omega : 9*(k+4)+73 ≤ 9*(j+4)+74))
  have h₂ := payFee h he ho hρ hρ' true (rightRegular k) hright hjet (htop true) (hguard true)
  have h₃ := Sharp.high_estimate he false hm hρ.pos hρ' (htop false) hb r
  have h₄ := Sharp.high_estimate he true hm hρ.pos hρ' (htop true) hb r
  filter_upwards [hp,h₁,h₂,h₃,h₄,hsym,hz.eventually (lt_mem_nhds (by norm_num : (7:ℝ)/8 < 1))]
      with i hi h₁i h₂i h₃i h₄i hsymi hmi
  have hε := (Radius.remainder r L hi j k J hρ).trans
    (add_le_add (add_le_add hsymi (add_le_add h₁i h₂i)) (add_le_add (h₃i.trans hx) (h₄i.trans hx)))
  change 7/8 < (T.switched (2^z) i).eval (blend j k) at hmi
  linarith only [hε,hmi]

#print axioms payFee
#print axioms retain

end EHReflect.Resolution.Radius
