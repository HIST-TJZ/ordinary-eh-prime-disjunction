import EHReflect.MomentMargin

/-! The two polynomial estimates hold uniformly in rank, direction,
and all fixed admissible scale choices. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Filter Topology Moments MeasureTheory

variable {ι : Type*} {u : Ultrafilter ι} {S : ι → ℕ}
    {o : Mode} {b B D C A : ℝ}

theorem quad_power (M : ℝ) : mainPower 2 M = quadMain M := by
  funext t
  simp [mainPower,powerSlope,quadMain]

theorem cube_power (M : ℝ) : mainPower 3 M = cubeMain M := by
  funext t
  simp [mainPower,powerSlope,cubeMain]

theorem powers_at (he : OrdinaryEH) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i))
    (hC : ShieldBound C) (hB : ReverseCost 2 B) (hD : ReverseCost 3 D)
    (hb' : 2*envelopeRate B C ≤ A) (hd' : 2*envelopeRate D C ≤ A)
    (ho : o.Allowed) (hb : 0 < b) (hl : b+o.loss < 1/12) :
    PolynomialRows u (fun i => o.row (board (S i))) o.a o.c b o.loss
      (common u S b) A := by
  intro k g hc hn hg ε hε
  obtain ⟨_,p⟩ := domain_exists ho hb hl k hc hn hg
  have hm := p.margin he hS hX hC hB (Or.inl rfl) ε hε
  have ht := p.margin he hS hX hC hD (Or.inr rfl) ε hε
  have hi : 0 ≤ ∫ t, g t ∂simplex k 1 := integral_nonneg hn
  filter_upwards [hm,ht] with i hm' ht'
  rw [Mode.count_quad ho,Mode.count_cube ho]
  rw [quad_power,show 2-1 = (1:ℕ) by decide,pow_one] at hm'
  rw [cube_power,show 3-1 = (2:ℕ) by decide] at ht'
  exact ⟨hm'.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb' p.span.le) hb.le) hi) _),
    ht'.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd' (sq_nonneg _)) hb.le) hi) _)⟩

theorem real_powers (he : OrdinaryEH) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i)) : ActualPowers u S := by
  obtain ⟨C,hC⟩ := shield_exists
  obtain ⟨B,hB⟩ := reverse_cost 2
  obtain ⟨D,hD⟩ := reverse_cost 3
  intro A₀
  let A := max A₀ (max (2*envelopeRate B C) (2*envelopeRate D C))
  have hb : 2*envelopeRate B C ≤ A := le_max_of_le_right (le_max_left _ _)
  have hd : 2*envelopeRate D C ≤ A := le_max_of_le_right (le_max_right _ _)
  exact ⟨A,le_max_left _ _,fun _ ho _ h₁ h₂ =>
    powers_at he hS hX hC hB hD hb hd ho h₁ h₂⟩

#print axioms real_powers
end EHReflect.Arithmetic
