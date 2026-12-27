import EHReflect.Integral16

/-! In units with r^128=1/2, allocate a convergent geometric series to
both factor bands and to the bump scale. No real exponent arithmetic
remains in this comparison. -/
noncomputable section
namespace EHReflect.Four
open MeasureTheory

def firstBudget (r D : ℝ) (n m l : ℕ) := D*r^(256*n)/r^(192*m+128*l)
def squareBudget (r D : ℝ) (n m l : ℕ) := D*r^(128*n+256*(m-n))/r^(128*l)
def massBudget (r D : ℝ) (m l : ℕ) := D/r^(160*m+128*l)
def fourthBudget (r D : ℝ) (m l : ℕ) := D*r^(512*l)/r^(128*m)

theorem slack (n m l : ℕ) :
    16*(n+m+l) + (192*m+128*l)*2 + 128*l*7 + (160*m+128*l)*3 + 128*m*4 ≤
    (256*n)*2 + (128*n+256*(m-n))*7 + (512*l)*4 := by omega

theorem budget {r D : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hD : 0 < D) (n m l : ℕ) :
    (firstBudget r D n m l)^2 * (squareBudget r D n m l)^7 *
    (massBudget r D m l)^3 * (fourthBudget r D m l)^4 ≤ (D*r^(n+m+l))^16 := by
  unfold firstBudget squareBudget massBudget fourthBudget
  rw [div_pow,div_pow,div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,
    div_le_iff₀ (by positivity)]
  have he := pow_le_pow_of_le_one hr.le hr' (slack n m l)
  rw [pow_add r (256*n*2+(128*n+256*(m-n))*7),pow_add r (256*n*2),
    pow_add r _ (128*m*4),pow_add r _ ((160*m+128*l)*3),pow_add r _ (128*l*7),
    pow_add r _ ((192*m+128*l)*2),mul_comm 16 (n+m+l),pow_mul r (n+m+l) 16,
    pow_mul r (192*m+128*l) 2,pow_mul r (128*l) 7,pow_mul r (160*m+128*l) 3,
    pow_mul r (128*m) 4,pow_mul r (256*n) 2,pow_mul r (128*n+256*(m-n)) 7,
    pow_mul r (512*l) 4] at he
  convert mul_le_mul_of_nonneg_left he (show 0 ≤ D^16 by positivity) using 1 <;> ring

variable {Ω : Type*} [MeasurableSpace Ω]

theorem band (μ : Measure Ω) (rank : Ω → ℕ) (x y : Ω → ℝ)
    {r D : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hD : 0 < D) (n m l : ℕ)
    (hi : Integrable (fun w => x w * y w) μ)
    (h₁ : BudgetBound μ (fun w => A (rank w) (x w)) (firstBudget r D n m l))
    (h₂ : BudgetBound μ (fun w => B (rank w) (x w)) (squareBudget r D n m l))
    (h₃ : BudgetBound μ (fun w => C (rank w)) (massBudget r D m l))
    (h₄ : BudgetBound μ (fun w => y w^4) (fourthBudget r D m l)) :
    (∫ w, ‖x w * y w‖ ∂μ) ≤ D * r^(n+m+l) :=
  holder_integral μ rank x y (by unfold firstBudget; positivity)
    (by unfold squareBudget; positivity) (by unfold massBudget; positivity)
    (by unfold fourthBudget; positivity) (by positivity) (budget hr hr' hD n m l)
    hi h₁ h₂ h₃ h₄

theorem steps (μ : Measure Ω) (f : ℕ → Ω → ℝ)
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
    StepsSummable μ f := by
  apply steps_of_bands μ f E hmeas hdis hcover hi (D := D) hr hr'
  intro n p
  have hix : Integrable (fun w => x n w * y w) μ := by
    simp only [← heq]
    exact (hi (n+1)).sub (hi n)
  simp only [heq]
  exact band (μ.restrict (E p)) rank (x n) y hr hr'.le hD n p.1 p.2
    hix.integrableOn (h₁ n p) (h₂ n p) (h₃ p) (h₄ p)

#print axioms steps
end EHReflect.Four
