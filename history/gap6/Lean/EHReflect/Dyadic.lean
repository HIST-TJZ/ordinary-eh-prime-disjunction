import EHReflect.Holder

/-! Summing both dyadic tails while keeping a strictly summable power of the bump width. -/

noncomputable section
namespace EHReflect
open MeasureTheory Filter

/-- The dyadic unit is encoded by r^60 = 1/2. The estimates only require 0 < r < 1. -/
def squareBudget (r D : ℝ) (n m l : ℕ) : ℝ :=
  D * r^(90*n + 120*(m-n)) / r^(60*l)
def massBudget (r D : ℝ) (m l : ℕ) : ℝ :=
  D / r^(96*m+60*l)
def sixthBudget (r D : ℝ) (m l : ℕ) : ℝ :=
  D * r^(360*l) / r^(60*m)

/-- In units of one sixtieth, the unallocated exponent is 3n before summing both bands. -/
theorem exponent_slack (n m l : ℕ) :
    6*(n+m+l) + (60*l)*3 + (96*m+60*l)*2 + 60*m ≤
      (90*n + 120*(m-n))*3 + 360*l := by omega

theorem budget_le {r D : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hD : 0 < D) (n m l : ℕ) :
    (squareBudget r D n m l)^3 * (massBudget r D m l)^2 * sixthBudget r D m l
      ≤ (D * r^(n+m+l))^6 := by
  unfold squareBudget massBudget sixthBudget
  rw [div_pow,div_pow,div_mul_div_comm, div_mul_div_comm,div_le_iff₀ (by positivity)]
  have he := pow_le_pow_of_le_one hr.le hr' (exponent_slack n m l)
  rw [pow_add, pow_add, pow_add, pow_add r (6*(n+m+l)) (60*l*3),
    mul_comm 6 (n+m+l), pow_mul r (n+m+l) 6, pow_mul r (60*l) 3,
    pow_mul r (96*m+60*l) 2, pow_mul r (90*n + 120*(m-n)) 3] at he
  convert mul_le_mul_of_nonneg_left he (show 0 ≤ D^6 by positivity) using 1 <;> ring

variable {Ω : Type*} [MeasurableSpace Ω]

structure BudgetBound (μ : Measure Ω) (f : Ω → ℝ) (a : ℝ) : Prop where
  finite : Integrable f μ
  upper : (∫ w, f w ∂μ) ≤ a

/-- This lemma is entirely local to a single set of the dyadic partition. -/
theorem single_band_bound (μ : Measure Ω) (rank : Ω → ℕ) (x y : Ω → ℝ)
    {r D : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hD : 0 < D) (n m l : ℕ)
    (hi : Integrable (fun w => x w * y w) μ)
    (hf : BudgetBound μ (fun w => tiltSq (rank w) (x w)) (squareBudget r D n m l))
    (hg : BudgetBound μ (fun w => tiltMass (rank w)) (massBudget r D m l))
    (hh : BudgetBound μ (fun w => y w^6) (sixthBudget r D m l)) :
    (∫ w, ‖x w * y w‖ ∂μ) ≤ D * r^(n+m+l) := by
  exact holder_integral μ rank x y
    (by unfold squareBudget; positivity) (by unfold massBudget; positivity)
    (by unfold sixthBudget; positivity) (by positivity)
    (budget_le hr hr' hD n m l) hi hf.finite hg.finite hh.finite hf.upper hg.upper hh.upper

theorem geometric_pair {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (fun p : ℕ × ℕ => r^p.1 * r^p.2) := by
  have h := summable_geometric_of_lt_one hr hr'
  exact h.mul_of_nonneg h (fun _ => pow_nonneg hr _) (fun _ => pow_nonneg hr _)

theorem steps_of_bands (μ : Measure Ω) (f : ℕ → Ω → ℝ)
    (E : ℕ × ℕ → Set Ω)
    (hmeas : ∀ i, MeasurableSet (E i))
    (hdis : Pairwise fun i j => Disjoint (E i) (E j))
    (hcover : ⋃ i, E i = Set.univ)
    (hi : ∀ n, Integrable (f n) μ)
    {r D : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hband : ∀ (n : ℕ) (p : ℕ × ℕ),
      (∫ w in E p, ‖f (n+1) w - f n w‖ ∂μ) ≤ D * r^(n+p.1+p.2)) :
    StepsSummable μ f := by
  let C := D * (∑' p : ℕ × ℕ, r^p.1 * r^p.2)
  apply stepsSummable_of_decay (C := C) hr.le hr'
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
  rw [he.tsum_eq, tsum_mul_left] at key
  unfold C
  convert key using 1
  ring

theorem steps_of_moments (μ : Measure Ω) (f : ℕ → Ω → ℝ)
    (E : ℕ × ℕ → Set Ω) (rank : Ω → ℕ) (x : ℕ → Ω → ℝ) (y : Ω → ℝ)
    (hmeas : ∀ i, MeasurableSet (E i))
    (hdis : Pairwise fun i j => Disjoint (E i) (E j))
    (hcover : ⋃ i, E i = Set.univ)
    (hi : ∀ n, Integrable (f n) μ)
    (heq : ∀ n w, f (n+1) w - f n w = x n w * y w)
    {r D : ℝ} (hr : 0 < r) (hr' : r < 1) (hD : 0 < D)
    (hf : ∀ n (p : ℕ × ℕ), BudgetBound (μ.restrict (E p))
      (fun w => tiltSq (rank w) (x n w)) (squareBudget r D n p.1 p.2))
    (hg : ∀ p : ℕ × ℕ, BudgetBound (μ.restrict (E p))
      (fun w => tiltMass (rank w)) (massBudget r D p.1 p.2))
    (hh : ∀ p : ℕ × ℕ, BudgetBound (μ.restrict (E p))
      (fun w => y w^6) (sixthBudget r D p.1 p.2)) :
    StepsSummable μ f := by
  apply steps_of_bands μ f E hmeas hdis hcover hi (D := D) hr hr'
  intro n p
  have hix : Integrable (fun w => x n w * y w) μ := by
    simp only [← heq]
    exact (hi (n+1)).sub (hi n)
  simp only [heq]
  exact single_band_bound (μ.restrict (E p)) rank (x n) y hr hr'.le hD n p.1 p.2
    hix.integrableOn (hf n p) (hg p) (hh p)

#print axioms steps_of_moments
end EHReflect
