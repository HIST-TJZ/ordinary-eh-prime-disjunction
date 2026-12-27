import EHReflect.K497SplitRateMargin

/-! Bound both completed polynomial tests using one constant for all permitted widths. -/
noncomputable section
namespace EHReflect.Resolution.K497Integration.Rate

open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Four
open scoped ContDiff

open Moments SizedLimit Leibniz
open ABudgetRate15Base (fraction part_pos part_paid curvature reverse_low)

def amount_split : ℝ := 650
theorem paid_split (B : ℝ) : totalRate_split B≤amount_split := (totalRate_lt_split B).le

-- Exact derivative energy obligations for the original two reversePower profiles.
structure EnergyCertificate_split : Prop where
  base : ∀ j : ℕ, j=2∨j=3 → energy497 (reversePower j)≤2999
  step : ∀ j : ℕ, j=2∨j=3 → ∀ t:ℝ, 0<t → energy497 (quotientStep (reversePower j) t)≤15999

variable {ι : Type*} {u : Ultrafilter ι} {S : ι → ℕ}
    {o : Mode} {b : ℝ}

theorem powers_split (cert : EnergyCertificate_split) (he : EHAt (stride (b+o.loss))) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i))
    (ho : o.Allowed) (hb : 0 < b) (hl : b+o.loss < 1/12) :
    PolynomialRows u (fun i => o.row (board (S i))) o.a o.c b o.loss
      (common u S b) amount_split := by
  intro k g hc hn hg ε hε
  obtain ⟨_,p⟩ := domain_exists ho hb hl k hc hn hg
  have hb' := paid_split (revPrice 2)
  have hd' := paid_split (revPrice 3)
  have hm := margin_split p he hS hX (reverseBound 2) (Or.inl rfl) (cert.base 2 (Or.inl rfl)) (cert.step 2 (Or.inl rfl)) ε hε
  have ht := margin_split p he hS hX (reverseBound 3) (Or.inr rfl) (cert.base 3 (Or.inr rfl)) (cert.step 3 (Or.inr rfl)) ε hε
  have hi : 0 ≤ ∫ t, g t ∂simplex k 1 := integral_nonneg hn
  filter_upwards [hm,ht] with i hm' ht'
  rw [Mode.count_quad ho,Mode.count_cube ho]
  rw [quad_power,show 2-1 = (1:ℕ) by decide,pow_one] at hm'
  rw [cube_power,show 3-1 = (2:ℕ) by decide] at ht'
  exact ⟨hm'.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb' p.span.le) hb.le) hi) _),
    ht'.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd' (sq_nonneg _)) hb.le) hi) _)⟩


#print axioms powers_split

end EHReflect.Resolution.K497Integration.Rate
