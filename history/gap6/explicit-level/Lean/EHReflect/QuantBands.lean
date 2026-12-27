import EHReflect.QuantSeries

/-! Explicit constants for the two geometric tails on the half profiles. -/
noncomputable section
namespace EHReflect.Four
open MeasureTheory Filter
variable {Ω : Type*} [MeasurableSpace Ω]

theorem priced_bands (μ : Measure Ω) (f : ℕ → Ω → ℝ)
    (E : ℕ × ℕ → Set Ω)
    (hmeas : ∀ i, MeasurableSet (E i))
    (hdis : Pairwise fun i j => Disjoint (E i) (E j))
    (hcover : ⋃ i, E i = Set.univ)
    (hi : ∀ n, Integrable (f n) μ)
    {r D : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hband : ∀ (n : ℕ) (p : ℕ × ℕ),
      (∫ w in E p, ‖f (n+1) w - f n w‖ ∂μ) ≤ D * r^(n+p.1+p.2)) :
    ∀ n, (∫ w, ‖f (n+1) w - f n w‖ ∂μ) ≤ D*((1-r)⁻¹*(1-r)⁻¹)*r^n := by
  intro n
  have hi' : IntegrableOn (fun w => ‖f (n+1) w - f n w‖) (⋃ i, E i) μ :=
    ((hi (n+1)).sub (hi n)).norm.integrableOn
  have he := hasSum_integral_iUnion hmeas hdis hi'
  rw [hcover, setIntegral_univ] at he
  have hlarge := (geometric_pair hr.le hr').mul_left (D * r^n)
  have hs : ∀ p : ℕ × ℕ, (∫ w in E p, ‖f (n+1) w - f n w‖ ∂μ) ≤
      D * r^n * (r^p.1 * r^p.2) := by
    intro p
    simpa only [pow_add,mul_assoc] using hband n p
  have key := he.summable.tsum_le_tsum hs hlarge
  rw [he.tsum_eq, tsum_mul_left,pair_series hr.le hr'] at key
  convert key using 1
  ring

theorem priced_steps (μ : Measure Ω) (f : ℕ → Ω → ℝ)
    (E : ℕ × ℕ → Set Ω) (rank : Ω → ℕ) (x : ℕ → Ω → ℝ) (y : Ω → ℝ)
    (hmeas : ∀ i, MeasurableSet (E i))
    (hdis : Pairwise fun i j => Disjoint (E i) (E j))
    (hcover : ⋃ i, E i = Set.univ)
    (hi : ∀ n, Integrable (f n) μ)
    (heq : ∀ n w, f (n+1) w - f n w = x n w * y w)
    {r D : ℝ} (hr : 0 < r) (hr' : r < 1) (hD : 0 < D)
    (h₁ : ∀ n (p : ℕ × ℕ), BudgetBound (μ.restrict (E p))
      (fun w => A (rank w) (x n w)) (firstBudget r D n p.1 p.2))
    (h₂ : ∀ n (p : ℕ × ℕ), BudgetBound (μ.restrict (E p))
      (fun w => B (rank w) (x n w)) (squareBudget r D n p.1 p.2))
    (h₃ : ∀ p : ℕ × ℕ, BudgetBound (μ.restrict (E p))
      (fun w => C (rank w)) (massBudget r D p.1 p.2))
    (h₄ : ∀ p : ℕ × ℕ, BudgetBound (μ.restrict (E p))
      (fun w => y w^4) (fourthBudget r D p.1 p.2)) :
    ∀ n, (∫ w, ‖f (n+1) w - f n w‖ ∂μ) ≤ D*((1-r)⁻¹*(1-r)⁻¹)*r^n := by
  apply priced_bands μ f E hmeas hdis hcover hi (D := D) hr hr'
  intro n p
  have hix : Integrable (fun w => x n w * y w) μ := by
    simp only [← heq]
    exact (hi (n+1)).sub (hi n)
  simp only [heq]
  exact band (μ.restrict (E p)) rank (x n) y hr hr'.le hD n p.1 p.2
    hix.integrableOn (h₁ n p) (h₂ n p) (h₃ p) (h₄ p)

def price (P M H : ℝ) :=
  max 1 (max (max (firstK P M) (secondK P M)) (max (massK P) (P*H)))

variable {μ : Measure Ω} {a c : Ω → Parts} {F : ℕ → ℝ → ℝ} {P : ℝ}

theorem priced_projection {M : ℝ}
    (hb : ∀ n, ∃ g, CenterBump (width n) M (fun x => F (n+1) x - F n x) g) (hP : 0 ≤ P)
    (ha : Measurable a) (hc : Measurable c) (h₁ : Projection μ a c P) (h₂ : Projection μ c a P)
    {Y : Parts → ℝ} {H : ℝ} (hy : FourthTest Y H)
    (hi : ∀ n, Integrable (fun z => Q (F n) (a z) * Y (c z)) μ) :
    ∀ n, (∫ z, ‖Q (F (n+1)) (a z)*Y (c z) - Q (F n) (a z)*Y (c z)‖ ∂μ) ≤
      price P M H*((1-rho)⁻¹*(1-rho)⁻¹)*rho^n := by
  let D := price P M H
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htop : max (max (firstK P M) (secondK P M)) (max (massK P) (P*H)) ≤ D := le_max_right _ _
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp htop
  obtain ⟨ha₁,ha₂⟩ := max_le_iff.mp h₃
  obtain ⟨ha₃,ha₄⟩ := max_le_iff.mp h₄
  let X := fun (n : ℕ) (z : Ω) => Q (fun t => F (n+1) t - F n t) (a z)
  apply priced_steps μ (fun n z => Q (F n) (a z)*Y (c z)) (blocks a c) (fun z => (a z).length) X (fun z => Y (c z))
    (blocks_meas ha hc) (blocks_disjoint a c) (blocks_cover a c) hi _ rho_pos rho_lt hD
  · intro n p
    obtain ⟨g,hg⟩ := hb n
    exact h₁.first hP hg ha₁ p
  · intro n p
    obtain ⟨g,hg⟩ := hb n
    exact h₁.second hP hg ha₂ p
  · exact h₁.mass hP ha₃
  · exact h₂.fourth hP hy ha₄
  · intro n z
    simp only [X,Q,diff_sub,sub_mul]

#print axioms priced_projection
end EHReflect.Four
