import EHReflect.K497RateMargin

/-! Bound both completed polynomial tests using one constant for all permitted widths. -/
noncomputable section
namespace EHReflect.Resolution.K497Integration.Rate

open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Four
open scoped ContDiff

open Moments SizedLimit Leibniz
open ABudgetRate15Base (fraction part_pos part_paid curvature reverse_low)

def amount : ℝ := 650
theorem paid (B : ℝ) : totalRate B≤amount := (totalRate_lt B).le

-- Exact derivative energy obligations for the original two reversePower profiles.
structure EnergyCertificate : Prop where
  base : ∀ j : ℕ, j=2∨j=3 → energy497 (reversePower j)≤8329
  step : ∀ j : ℕ, j=2∨j=3 → ∀ t:ℝ, 0<t → energy497 (quotientStep (reversePower j) t)≤8329

variable {ι : Type*} {u : Ultrafilter ι} {S : ι → ℕ}
    {o : Mode} {b : ℝ}

theorem powers (cert : EnergyCertificate) (he : EHAt (stride (b+o.loss))) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i))
    (ho : o.Allowed) (hb : 0 < b) (hl : b+o.loss < 1/12) :
    PolynomialRows u (fun i => o.row (board (S i))) o.a o.c b o.loss
      (common u S b) amount := by
  intro k g hc hn hg ε hε
  obtain ⟨_,p⟩ := domain_exists ho hb hl k hc hn hg
  have hb' := paid (revPrice 2)
  have hd' := paid (revPrice 3)
  have hm := margin p he hS hX (reverseBound 2) (Or.inl rfl) (cert.base 2 (Or.inl rfl)) (cert.step 2 (Or.inl rfl)) ε hε
  have ht := margin p he hS hX (reverseBound 3) (Or.inr rfl) (cert.base 3 (Or.inr rfl)) (cert.step 3 (Or.inr rfl)) ε hε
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

end EHReflect.Resolution.K497Integration.Rate
