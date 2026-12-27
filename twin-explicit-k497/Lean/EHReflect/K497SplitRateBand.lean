import EHReflect.K497PointMass
import EHReflect.K497SplitPulse
import EHReflect.ABudgetRate15BaseBand
noncomputable section
namespace EHReflect.Resolution.K497Integration.Rate
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Four
open scoped ContDiff
open Moments SizedLimit
variable {o : Mode} {X k : ℕ} {δ b r D B : ℝ} {f : Parts → ℝ} {F : ℝ → ℝ}

theorem pulse_split (h : AbsRoom o X k δ b r D f) (hC : Guard X shieldRate)
    (hf : ShortProfile B r r F)
    (hslots : ∀ a : ℝ, ∀ p∈points X a, Test.norm X ((boost X a r F).slot p)≤(if p=1 then 3000 else 16000)/r)
    (hmass : ∀ a : ℝ, 0<a → a≤1 → (∑ p∈points X a,(1/(p:ℝ))*Arithmetic.pulse X a p)≤151/100)
    (i : ℕ) :
    o.charge X k (fun x T Z => f x * (energyAt X r r F i T * shieldAt X b Z)) ≤
      o.ratio X * (pulseRate/r * (shieldRate/b * probe X k f)) +
      D*B^2 * Test.totalError δ k X := by
  have hh := h.bands
  have hr : Sized X r := (floor_size hh.window).up hh.cut hh.small.le
  have ht := ready_split hf hh.window hr (bandTop_pos hh.pos i) (hslots _) (hmass _ (bandTop_pos hh.pos i) ((bandTop_le hh.pos i).trans hh.small.le))
  refine incomeBound ht h.stage hC h.size h.prefix_ok ?_ true
  intro x hx hx' he
  linarith only [h.fits x hx hx' he,bandTop_le hh.pos i]

def stat_split (o : Mode) (X k : ℕ) (δ b r D B : ℝ) (f : Parts → ℝ) :=
  o.ratio X * ((lead/r/b)*probe X k f)+D*(scale⁻¹*B^2+scale)*Test.totalError δ k X

theorem stat_nn_split (h : AbsRoom o X k δ b r D f) (B : ℝ) : 0≤stat_split o X k δ b r D B f := by
  have h₁ := h.stage.allowed.ratio_nn X
  have h₂ := probe_nn h.prefix_ok.nonneg X k
  have h₃ := h.prefix_ok.pos
  have h₄ := h.size.pos
  have h₅ := h.bands.pos
  have h₆ := Test.totalError_nn δ k X
  unfold stat_split lead shieldRate pulseRate scale
  positivity

theorem band_charge_split (h : AbsRoom o X k δ b r D f) (hC : Guard X shieldRate)
    (hf : ShortProfile B r r F)
    (hslots : ∀ a : ℝ, ∀ p∈points X a, Test.norm X ((boost X a r F).slot p)≤(if p=1 then 3000 else 16000)/r)
    (hmass : ∀ a : ℝ, 0<a → a≤1 → (∑ p∈points X a,(1/(p:ℝ))*Arithmetic.pulse X a p)≤151/100)
    (i : ℕ) : o.charge X k (pair X r b f F i)≤stat_split o X k δ b r D B f := by
  have hs : 0<scale := by norm_num [scale]
  have h₁ := pulse_split h hC hf hslots hmass i
  have h₂ := ABudgetRate15Base.rough_band h hC i
  unfold pair
  rw [Mode.charge_add,Mode.charge_mul,Mode.charge_mul,Mode.charge_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr hs).le)
    (mul_le_mul_of_nonneg_left h₂ hs.le)).trans_eq ?_
  unfold stat_split lead
  ring

theorem fixed_profile_split (h : AbsRoom o X k δ b r D f) (hC : Guard X shieldRate)
    (hf : ShortProfile B r r F)
    (hslots : ∀ a : ℝ, ∀ p∈points X a, Test.norm X ((boost X a r F).slot p)≤(if p=1 then 3000 else 16000)/r)
    (hmass : ∀ a : ℝ, 0<a → a≤1 → (∑ p∈points X a,(1/(p:ℝ))*Arithmetic.pulse X a p)≤151/100) :
    o.charge X k (absolutePay X r b f F)≤stat_split o X k δ b r D B f :=
  fixed_profile_of_band h (stat_nn_split h B) (band_charge_split h hC hf hslots hmass)

#print axioms pulse_split
#print axioms band_charge_split
#print axioms fixed_profile_split
end EHReflect.Resolution.K497Integration.Rate
