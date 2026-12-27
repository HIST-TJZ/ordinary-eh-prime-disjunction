import EHReflect.RadiusPrice
import EHReflect.RadiusPartner

/-! The two opposing minimum factors cancel on the discarded set. Either arm may be even. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate Four Mirror

variable {ρ : ℝ} {L r : ℕ} {x y : Pair → Parts} {z : Pair}

def fee (ρ : ℝ) (r L : ℕ) (x y : Pair → Parts) (F : ℝ → ℝ) :=
  multiplier • chargeCut ρ r (2^L) x F + multiplier⁻¹ • partner ρ r x y F

theorem feeNN (ha : Facing x y) (hρ : 0 < ρ) (r L : ℕ) (F : ℝ → ℝ) (z : Pair) :
    0 ≤ fee ρ r L x y F z :=
  add_nonneg (arm_nn ρ r L x F z)
    (mul_nonneg (inv_nonneg.mpr positive.le) (partner_nn ha hρ r F z))

theorem oneArm (ha : Facing x y) (hρ : Down 2 ρ (-L)) (he : z ∈ discarded ρ r x)
    (hl : (y z).length ≤ r) (F G : ℝ → ℝ) :
    |Q F (x z)*Q G (y z)| ≤ fee ρ r L x y F z + fee ρ r L y x G z := by
  have h₁ := mul_nonneg (inv_nonneg.mpr positive.le) (partner_nn ha hρ.pos r F z)
  have h₂ := arm_nn ρ r L y G z
  have hs : z ∈ {w | ρ ≤ Limit.inner w ∧ (y w).length ≤ r} := ⟨he.1,hl⟩
  have hu := he.1.trans (ha z).2.1
  simp only [fee,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply le_trans _ (add_le_add (le_add_of_nonneg_right h₁) (le_add_of_nonneg_left h₂))
  rw [chargeCut,cut,indicator_of_mem he,radius_exact hρ hu,partner,indicator_of_mem hs]
  exact shared _ _ _ (hρ.pos.trans_le hu)

theorem low (hρ : Down 2 ρ (-L)) (hw : ρ ≤ Limit.inner z) (ho : ¬Retain ρ z)
    (hl : (first z).length ≤ r) (hl' : (last z).length ≤ r) (j k : ℕ) :
    |blend j k z| ≤ fee ρ r L first last (sym j) z + fee ρ r L last first (approximant k) z := by
  rcases Nat.even_or_odd (first z).length with ha|ha
  · exact oneArm forwardFacing hρ ⟨hw,ha,hl⟩ hl' _ _
  rcases Nat.even_or_odd (last z).length with hc|hc
  · rw [blend,mul_comm,add_comm]
    exact oneArm reverseFacing hρ ⟨hw,hc,hl'⟩ hl _ _
  exact (ho ⟨hw,ha,hc⟩).elim

#print axioms feeNN
#print axioms oneArm
#print axioms low

end EHReflect.Resolution.Radius
