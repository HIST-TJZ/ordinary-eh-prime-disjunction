import EHReflect.OppMoment

/-! The reversed power rows require exactly the original ordinary level. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Filter Topology MeasureTheory Moments
open scoped ContDiff

variable {ι : Type*} {u : Ultrafilter ι} {S : ι → ℕ}
    {o : Mode} {b B D C A : ℝ}

theorem flipped_powers (he : EHAt (stride (b+o.loss))) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i))
    (hC : ShieldBound C) (hB : ReverseCost 2 B) (hD : ReverseCost 3 D)
    (hb' : 2*envelopeRate B C ≤ A) (hd' : 2*envelopeRate D C ≤ A)
    (ho : o.Allowed) (hb : 0 < b) (hl : b+o.loss < 1/12) :
    PolynomialRows u (fun i => o.row (board (S i))) o.c o.a b o.loss
      (common u S b) A := by
  intro k g hc hn hg ε hε
  obtain ⟨_,p⟩ := domain_exists ho hb hl k hc hn hg
  have hm := p.flip_margin he hS hX hC hB (Or.inl rfl) ε hε
  have ht := p.flip_margin he hS hX hC hD (Or.inr rfl) ε hε
  have hi : 0 ≤ ∫ t, g t ∂simplex k 1 := integral_nonneg hn
  filter_upwards [hm,ht] with i hm' ht'
  rw [Mode.flipped_quad ho,Mode.flipped_cube ho]
  rw [quad_power,show 2-1 = (1:ℕ) by decide,pow_one] at hm'
  rw [cube_power,show 3-1 = (2:ℕ) by decide] at ht'
  exact ⟨hm'.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb' p.span.le) hb.le) hi) _),
    ht'.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd' (sq_nonneg _)) hb.le) hi) _)⟩


#print axioms flipped_powers
end EHReflect.Arithmetic
