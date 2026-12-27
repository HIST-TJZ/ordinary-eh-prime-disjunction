import EHReflect.WeightPaid

/-! Pay a square only on the even arm and use the ordinary reference square on the other arm. -/
noncomputable section
namespace EHReflect.Resolution.Weighted
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Four Mirror

variable {ρ : ℝ} {r L : ℕ} {x y : Pair → Parts} {z : Pair} {F G : ℝ → ℝ}

def fee (ρ : ℝ) (r L : ℕ) (x y : Pair → Parts) (F : ℝ → ℝ) :=
  price L • cut ρ r x F + (price L)⁻¹ • Speed.gain ρ (ρ/400) x y (rankSq F)

theorem feeNN (ρ : ℝ) (r L : ℕ) (x y : Pair → Parts) (F : ℝ → ℝ) (z : Pair) :
    0 ≤ fee ρ r L x y F z :=
  add_nonneg (mul_nonneg (price_pos L).le (cutNN _ _ _ _ _))
    (mul_nonneg (inv_nonneg.mpr (price_pos L).le)
      (Speed.gain_nn _ _ _ _ (fun _ => sq_nonneg _) _))

theorem splitPrice (x y : ℝ) (L : ℕ) :
    |x*y| ≤ price L*x^2+(price L)⁻¹*y^2 := by
  have hp := price_pos L
  rw [abs_mul]
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add,← mul_assoc _ (price L)⁻¹,mul_inv_cancel₀ hp.ne',one_mul]
  have hh := sq_nonneg (price L*|x|-|y|)
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at hh
  linarith only [hh,mul_nonneg hp.le (mul_nonneg (abs_nonneg x) (abs_nonneg y))]

theorem oneArm (hx : Facing x y) (hρ : 0 < ρ) (he : z ∈ discarded ρ r x)
    (F G : ℝ → ℝ) (L : ℕ) :
    |Q F (x z)*Q G (y z)| ≤ fee ρ r L x y F z + fee ρ r L y x G z := by
  have hp := price_pos L
  have h₁ := mul_nonneg (inv_nonneg.mpr hp.le)
    (Speed.gain_nn (g:=rankSq F) ρ (ρ/400) x y (fun _ => sq_nonneg _) z)
  have h₂ := mul_nonneg hp.le (cutNN ρ r y G z)
  have hs : z ∈ {w | ρ ≤ least (y w) ∧ ρ/400 ≤ least (x w)} :=
    ⟨he.1.trans (hx z).2.2, by linarith only [hρ,he.1,(hx z).2.1]⟩
  have hv := splitPrice (Q F (x z)) (Q G (y z)) L
  simp only [fee,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply le_trans _ (add_le_add (le_add_of_nonneg_right h₁) (le_add_of_nonneg_left h₂))
  rw [cut,indicator_of_mem he,Speed.gain,indicator_of_mem hs]
  exact hv

theorem low (hρ : 0 < ρ) (hw : ρ ≤ Limit.inner z) (ho : ¬Retain ρ z)
    (hl : (first z).length ≤ r) (hl' : (last z).length ≤ r) (j k L : ℕ) :
    |blend j k z| ≤ fee ρ r L first last (sym j) z + fee ρ r L last first (approximant k) z := by
  rcases Nat.even_or_odd (first z).length with ha|ha
  · exact oneArm forwardFacing hρ ⟨hw,ha,hl⟩ _ _ _
  rcases Nat.even_or_odd (last z).length with hc|hc
  · rw [blend,mul_comm,add_comm]
    exact oneArm reverseFacing hρ ⟨hw,hc,hl'⟩ _ _ _
  exact (ho ⟨hw,ha,hc⟩).elim

#print axioms feeNN
#print axioms splitPrice
#print axioms oneArm
#print axioms low
end EHReflect.Resolution.Weighted
