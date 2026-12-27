import EHReflect.ABudgetRate15BaseCore

/-! Balance the marked pulse and the plain square with reciprocal constants. -/
noncomputable section
namespace EHReflect.Resolution.ABudgetRate15

open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Four
open scoped ContDiff

open Moments SizedLimit
open ABudgetRate15Base (scale scale_pos pair) 

variable {o : Mode} {X k N i : ℕ} {δ b r D B C L K : ℝ} {f : Parts → ℝ} {F : ℝ → ℝ}

theorem scaled_am {x a P : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ P)
    (hx : x^2 ≤ a^4 * P) : |x| ≤ a * (scale⁻¹ * P + scale * a^2)/2 := by
  have h := scale_pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  have ht : (scale⁻¹*P)*(scale*a^2)=P*a^2 := by field_simp; ring
  have hu : 4*(scale⁻¹*P)*(scale*a^2) ≤ (scale⁻¹*P+scale*a^2)^2 := by nlinarith [sq_nonneg (scale⁻¹*P-scale*a^2)]
  apply hx.trans
  have hk := mul_le_mul_of_nonneg_left hu (sq_nonneg a)
  rw [mul_assoc (4:ℝ) _ _,ht] at hk
  nlinarith only [hk]

theorem single_point (h : AbsRoom o X k δ b r D f)
    (hc : ∀ T, ResidualInt X T → ∃ i ∈ range N, InScale X r T i)
    (F : ℝ → ℝ) (x : Parts) (T Z : ℕ) (ht : ResidualInt X T) :
    absolutePay X r b f F x T Z ≤
      ∑ i ∈ range N, dy i * pair X r b f F i x T Z / 2 := by
  obtain ⟨j,hj,hi⟩ := hc _ ht
  have hz : 0 ≤ shieldAt X b Z := shield_nn _ _ _
  have hn := h.prefix_ok.nonneg x
  have hh (i : ℕ) (_ : i ∈ range N) : 0 ≤ dy i * pair X r b f F i x T Z / 2 := by
    have he := energy_nn X r r F i T
    have hu := rough_nn X r i T
    have hd := dy_pos i
    have := scale_pos
    unfold pair
    positivity
  apply le_trans _ (single_le_sum hh hj)
  have hs := scaled_am (dy_pos j).le (energy_nn X r r F j T)
    (hi.square h.bands ht le_rfl F)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hz) hn).trans_eq ?_
  simp only [pair,roughAt,hi.rough h.bands ht]
  ring


#print axioms scaled_am
#print axioms single_point
end EHReflect.Resolution.ABudgetRate15
