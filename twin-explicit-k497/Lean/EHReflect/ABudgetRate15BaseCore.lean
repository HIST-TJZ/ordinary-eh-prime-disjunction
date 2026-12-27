import EHReflect.ABudgetRate15BasePrice

/-! Balance the marked pulse and the plain square with reciprocal constants. -/
noncomputable section
namespace EHReflect.Resolution.ABudgetRate15Base

open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Four
open scoped ContDiff

open Moments SizedLimit 

variable {o : Mode} {X k N i : ℕ} {δ b r D B C L K : ℝ} {f : Parts → ℝ} {F : ℝ → ℝ}

theorem scaled_am {x a P : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ P)
    (hx : x^2 ≤ a^4 * P) : |x| ≤ a * (scale⁻¹ * P + scale * a^2) := by
  have h := scale_pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  refine hx.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left
    (Arithmetic.product_square (scale⁻¹*P) (scale*a^2)) (sq_nonneg a)))
  field_simp
  ring

def pair (X : ℕ) (r b : ℝ) (f : Parts → ℝ) (F : ℝ → ℝ) (i : ℕ) : Payoff :=
  fun x T Z =>
    scale⁻¹ * (f x * (energyAt X r r F i T * shieldAt X b Z)) +
    scale * ((dy i)^2 * (f x * (roughAt X r i T * shieldAt X b Z)))

theorem single_point (h : AbsRoom o X k δ b r D f)
    (hc : ∀ T, ResidualInt X T → ∃ i ∈ range N, InScale X r T i)
    (F : ℝ → ℝ) (x : Parts) (T Z : ℕ) (ht : ResidualInt X T) :
    absolutePay X r b f F x T Z ≤
      ∑ i ∈ range N, dy i * pair X r b f F i x T Z := by
  obtain ⟨j,hj,hi⟩ := hc _ ht
  have hz : 0 ≤ shieldAt X b Z := shield_nn _ _ _
  have hn := h.prefix_ok.nonneg x
  have hh (i : ℕ) (_ : i ∈ range N) : 0 ≤ dy i * pair X r b f F i x T Z := by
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


open Arithmetic.Batch in
theorem plain {X : ℕ} {C b : ℝ} (hC : Guard X C)
    (hb : Sized X b) : (simple b).Ready X 1 (2*b) (C/b) := by
  have he : (simple b).amount X = Test.norm X (shield b) := by simp [simple,Batch.amount]
  refine ⟨singleton_subset_iff.mpr (mem_insert_self _ _),zero_le_one,?_,
    (hC.bound hb).1.trans he.ge,he.le.trans (hC.bound hb).2⟩
  intro p hp
  have hp' : p = 1 := mem_singleton.mp hp
  subst p
  exact ⟨1,2*b,shield_ctrl hb.pos,by simp [simple],by simp [coord]⟩


#print axioms scaled_am
#print axioms single_point
#print axioms plain

end EHReflect.Resolution.ABudgetRate15Base
