import EHReflect.FifthMean

/-! Rescaled first moment and mass at equal exponential cost. -/
noncomputable section
namespace EHReflect.Resolution.Fifth
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

def firstK (P M : ℝ) := P*200*16*M*(81/128)^2*Real.exp (2*(81/128)*Real.log 2)/16^2
def massK (P : ℝ) := P*200*(162/128)*Real.exp (162/128*Real.log 2)

def firstBudget (r D : ℝ) (n m l : ℕ) := D*r^(256*n)/r^(162*m+128*l)
def massBudget (r D : ℝ) (m l : ℕ) := D/r^(162*m+128*l)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a c : Ω → Parts}
  {P D M : ℝ} {n : ℕ} {F g : ℝ → ℝ}

theorem firstBudget_bound (h : Projection μ a c P) (hP : 0 ≤ P)
    (hb : CenterBump (width n) M F g) (hD : firstK P M ≤ D) (p : ℕ × ℕ) :
    BudgetBound (μ.restrict (blocks a c p)) (fun z => firstTest (a z).length (Q F (a z)))
      (firstBudget rho D n p.1 p.2) := by
  obtain ⟨j,hj⟩ := h.adjust_full (w:=fun i => (81/128:ℝ)^i) hP p (fun _ => by positivity)
    hb.profile.absQ_test (fun _ => abs_nonneg _)
  have hr := rho_pos
  have ht := hb.first_total (low_pos p.1) (low_le _) (by norm_num : (0:ℝ) ≤ 81/128) j
  rw [exp_low (2*(81/128)) 162 (by norm_num)] at ht
  apply hj.mono
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 200))
    (div_nonneg hP (dy_pos p.2).le)).trans
  unfold firstBudget
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ rho^(256*n))) (by positivity))
  rw [width,dy_rho,dy_rho,pow_add,show 256*n=(128*n)*2 by omega,pow_mul rho (128*n)]
  unfold firstK
  exact le_of_eq (by field_simp; ring)

theorem massBudget_bound (h : Projection μ a c P) (hP : 0 ≤ P)
    (hD : massK P ≤ D) (p : ℕ × ℕ) :
    BudgetBound (μ.restrict (blocks a c p)) (fun z => massTest (a z).length)
      (massBudget rho D p.1 p.2) := by
  obtain ⟨j,hj⟩ := h.adjust_full (w:=fun i => (162/128:ℝ)^i) hP p (fun _ => by positivity)
    (fun k => STest.const k 1) (fun _ => zero_le_one)
  simp only [adjusted,mul_one] at hj
  have hr := rho_pos
  have ht := mass_total_bound (low_pos p.1) (low_le _) zero_le_one le_rfl
    (by norm_num : (0:ℝ) ≤ 162/128) j
  rw [one_mul,exp_low (162/128) 162 (by norm_num)] at ht
  apply hj.mono
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 200))
    (div_nonneg hP (dy_pos p.2).le)).trans
  unfold massBudget
  refine le_trans ?_ (div_le_div_of_nonneg_right hD (by positivity))
  rw [dy_rho,pow_add]
  unfold massK
  exact le_of_eq (by field_simp; ring)


#print axioms firstBudget_bound
#print axioms massBudget_bound

end EHReflect.Resolution.Fifth
