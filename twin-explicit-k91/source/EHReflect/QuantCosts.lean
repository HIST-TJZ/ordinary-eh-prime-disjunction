import EHReflect.QuantTransition
import EHReflect.OneCosts

/-! All constants used in the arithmetic row estimates are now
specified by elementary operations. -/
noncomputable section
namespace EHReflect.Resolution
open Arithmetic Short Limit

theorem derivative_cost {F : ℝ → ℝ} {k : ℕ} {B : ℝ} (h : SmoothCost (k+1) B F) :
    SmoothCost k B (deriv F) := by
  obtain ⟨g,hg,hc⟩ := h.2
  rw [show deriv F = g from funext fun x => (hg x).deriv]
  exact hc

theorem reverse_explicit (j : ℕ) : ReverseCost j (reversePrice j) := by
  have hz := Four.zero_deriv_tail (reverse_zero j)
  have hp {F : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hg : Ends F)
      (hc : SmoothCost 5 (reversePrice j) F) : ShortProfile (reversePrice j) s s F :=
    ⟨hs,hg,hc,fun _ hx => hg _ ((one_le_div hs).mpr hx.le)⟩
  intro s hs
  refine ⟨hp hs (fun x hx => reverse_zero j _ (by linarith)) (lower_cost (reverse_numeric j)),
    fun t ht => ?_⟩
  exact hp hs (fun x hx => hz (x+t) (by linarith))
    (slide_cost (derivative_cost (reverse_numeric j)) ht)

def shieldPrice := max 1 (sqConst (transitionPrice 4))

theorem shield_explicit : ShieldBound shieldPrice := by
  refine ⟨le_max_left _ _,?_⟩
  intro X b hw hb
  rw [shield_norm]
  obtain ⟨h₀,h₁⟩ := paired_bounds (k:=0) hw hb.pos hb.le hb.large hb.pre_le base_ends
    (base_numeric 4)
  exact ⟨h₀,h₁.trans (div_le_div_of_nonneg_right (le_max_right _ _) hb.pos.le)⟩

theorem approx_explicit (j : ℕ) :
    ShortProfile (approxPrice j) 1 (1/2-Four.width j/2) (Four.approximant j) := by
  refine ⟨one_pos,fun _ ht => Four.profile_zero (Four.width_pos j) ?_,
    lower_cost (profile_numeric j),?_⟩
  · linarith [Four.width_pos j]
  · intro x hx
    rw [rescale,div_one]
    exact Four.profile_zero (Four.width_pos j) hx.le

def explicitCosts : Costs where
  cap := shieldPrice
  base := transitionPrice 5
  two := reversePrice 2
  three := reversePrice 3
  half := approxPrice
  hcap := shield_explicit
  hbase := fun _ hb => ⟨hb,base_ends,base_numeric 5,fun _ hx => profile_vanish hb hx.le⟩
  htwo := reverse_explicit 2
  hthree := reverse_explicit 3
  hhalf := approx_explicit

#print axioms explicitCosts
end EHReflect.Resolution
