import EHReflect.BetaMean

/-! The opposite rank multiplier is paid by the unmarked reference mass. -/
noncomputable section
namespace EHReflect.Resolution.Beta
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

def cap : ℝ := 200*Sharp.allowance
def massBill (m : ℕ) := (2:ℝ)^22/rho^(172*m)
theorem capNN : 0 ≤ cap := by norm_num [cap,Sharp.allowance]
theorem massCash : cap*200*(172/128)*Real.exp (172/128*Real.log 2) ≤ 2^22 := by
  have h := Fifth.expHigh (a:=172/128) (by norm_num)
  unfold cap Sharp.allowance
  linarith only [h]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a c : Ω → Parts}

theorem massBound (h : Projection μ a c cap) (m : ℕ) :
    BudgetBound (μ.restrict (blocks a c (m,0))) (fun z => massTest (a z).length)
      (massBill m) := by
  obtain ⟨j,hj⟩ := h.adjust_full (w:=fun i => (172/128:ℝ)^i) capNN (m,0)
    (fun _ => by positivity) (fun k => STest.const k 1) (fun _ => zero_le_one)
  simp only [adjusted,mul_one,dy,pow_zero,div_one] at hj
  have hr := rho_pos
  have ht := mass_total_bound (low_pos m) (low_le _) zero_le_one le_rfl
    (by norm_num : (0:ℝ) ≤ 172/128) j
  rw [one_mul,exp_low (172/128) 172 (by norm_num)] at ht
  apply hj.mono
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 200))
    capNN).trans
  unfold massBill
  refine le_trans ?_ (div_le_div_of_nonneg_right massCash (by positivity))
  exact le_of_eq (by field_simp; ring)

#print axioms capNN
#print axioms massCash
#print axioms massBound

end EHReflect.Resolution.Beta
