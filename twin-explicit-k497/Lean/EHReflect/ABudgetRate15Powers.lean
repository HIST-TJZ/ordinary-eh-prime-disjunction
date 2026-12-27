import EHReflect.ABudgetRate15Margin

/-! Bound both completed polynomial tests using one constant for all permitted widths. -/
noncomputable section
namespace EHReflect.Resolution.ABudgetRate15

open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Four
open scoped ContDiff

open Moments SizedLimit Leibniz
open ABudgetRate15Base (curvature fraction part_pos part_paid reverse_low leadingRate scale shieldRate)

def amount : ℝ := 2^15
theorem paid (j : ℕ) (B : ℝ) : totalRate (curvature j) B≤amount := by
  have h : leadingRate (curvature j)/2+1≤amount := by
    norm_num [leadingRate,curvature,amount,shieldRate,scale,SizedLimit.cap4half]
  exact (add_le_add_left (part_paid B) _).trans h

variable {ι : Type*} {u : Ultrafilter ι} {S : ι → ℕ}
    {o : Mode} {b : ℝ}

theorem powers (he : EHAt (stride (b+o.loss))) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i))
    (ho : o.Allowed) (hb : 0 < b) (hl : b+o.loss < 1/12) :
    PolynomialRows u (fun i => o.row (board (S i))) o.a o.c b o.loss
      (common u S b) amount := by
  intro k g hc hn hg ε hε
  obtain ⟨_,p⟩ := domain_exists ho hb hl k hc hn hg
  have hb' := paid 2 (revPrice 2)
  have hd' := paid 3 (revPrice 3)
  have hm := margin p he hS hX (reverseBound 2) (Or.inl rfl) ε hε
  have ht := margin p he hS hX (reverseBound 3) (Or.inr rfl) ε hε
  have hi : 0 ≤ ∫ t, g t ∂simplex k 1 := integral_nonneg hn
  filter_upwards [hm,ht] with i hm' ht'
  rw [Mode.count_quad ho,Mode.count_cube ho]
  rw [quad_power,show 2-1 = (1:ℕ) by decide,pow_one] at hm'
  rw [cube_power,show 3-1 = (2:ℕ) by decide] at ht'
  exact ⟨hm'.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb' p.span.le) hb.le) hi) _),
    ht'.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd' (sq_nonneg _)) hb.le) hi) _)⟩


#print axioms powers

end EHReflect.Resolution.ABudgetRate15
