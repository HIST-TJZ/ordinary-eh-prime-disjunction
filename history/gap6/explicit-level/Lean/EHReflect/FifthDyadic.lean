import EHReflect.FifthIntegral
import EHReflect.FifthProjection

/-! There is a summable rate in m and a faster rate in n. -/
noncomputable section
namespace EHReflect.Resolution.Fifth
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

theorem room (n m : ℕ) :
    (4*n+m)*5 + 162*m + 162*m*2 ≤ 256*n + (128*n+256*(m-n))*2 := by omega

variable {a b c D : ℝ}

theorem bill (ha : 0 ≤ a) (h : a*b^2*c^2 ≤ D^5) (n m : ℕ) :
    firstBudget rho a n m 0 * (Four.squareBudget rho b n m 0)^2 *
      (massBudget rho c m 0)^2 ≤ (D*(rho^4)^n*rho^m)^5 := by
  have hr := rho_pos
  unfold firstBudget Four.squareBudget massBudget
  simp only [mul_zero,add_zero,pow_zero,div_one,div_pow]
  rw [div_mul_eq_mul_div,div_mul_div_comm,div_le_iff₀ (by positivity)]
  have he := pow_le_pow_of_le_one hr.le rho_lt.le (room n m)
  rw [pow_add rho (256*n),pow_add rho _ (162*m*2),pow_add rho _ (162*m),
    pow_mul rho _ 5,pow_add rho (4*n),pow_mul rho 4 n,pow_mul rho (162*m) 2,
    pow_mul rho (128*n+256*(m-n)) 2] at he
  have hn : 0 ≤ a*b^2*c^2 := by
    exact mul_nonneg (mul_nonneg ha (sq_nonneg _)) (sq_nonneg _)
  convert mul_le_mul h he (by positivity) (hn.trans h) using 1 <;> ring

structure Cost (P M D : ℝ) where
  x : ℝ
  y : ℝ
  z : ℝ
  xpos : 0 < x
  ypos : 0 < y
  zpos : 0 < z
  dpos : 0 < D
  one : firstK P M ≤ x
  two : Four.secondK P M ≤ y
  three : massK P ≤ z
  size : x*y^2*z^2 ≤ D^5

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → Parts} {P M : ℝ} {n : ℕ} {F g : ℝ → ℝ}

theorem block (hc : Cost P M D) (hP : 0 ≤ P)
    (h : Projection μ u v P) (hb : CenterBump (width n) M F g)
    (hi : Integrable (fun w => Q F (u w) * Four.single (v w)) μ) (m : ℕ) :
    (∫ w in blocks u v (m,0), ‖Q F (u w) * Four.single (v w)‖ ∂μ)
      ≤ D*(rho^4)^n*rho^m := by
  have h₀ := rho_pos
  have h₁ := hc.xpos
  have h₂ := hc.ypos
  have h₃ := hc.zpos
  have h₄ := hc.dpos
  refine interpolate _ (fun w => (u w).length) (fun w => Q F (u w))
    (fun w => Four.single (v w)) (by unfold firstBudget; positivity)
    (by unfold Four.squareBudget; positivity) (by unfold massBudget; positivity)
    (by positivity) (bill h₁.le hc.size n m) ?_ hi.integrableOn
    (firstBudget_bound h hP hb hc.one (m,0))
    (h.second hP hb hc.two (m,0))
    (massBudget_bound h hP hc.three (m,0))
  intro w
  change |Four.single (v w)| ≤ 1/2
  unfold Four.single rankOne
  split <;> norm_num [abs_of_pos (by norm_num : (0:ℝ)<1/2)]

#print axioms room
#print axioms bill
#print axioms block

end EHReflect.Resolution.Fifth
