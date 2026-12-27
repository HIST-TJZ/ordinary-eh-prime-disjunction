import EHReflect.BetaMass

/-! A geometric envelope centered nine bands beyond the residual width. The spare constant pays the displacement. -/
noncomputable section
namespace EHReflect.Resolution.Beta
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

def squareBill (k m : ℕ) := (2:ℝ)^35*rho^(192*k+256*(m-(k+9)))
def taper (a m : ℕ) := (rho^42)^(m-a+(a-m))
def charge (k m : ℕ) := (2:ℝ)^36*rho^(10*k)*taper (k+9) m

theorem room (k m : ℕ) :
    (10*k+42*(m-(k+9)+(k+9-m)))*2 + 172*m ≤
      (192*k + 256*(m-(k+9)))+128*15 := by omega

theorem bill (k m : ℕ) : squareBill k m * massBill m ≤ (charge k m)^2 := by
  have hr := rho_pos
  have hu := pow_le_pow_of_le_one hr.le rho_lt.le (room k m)
  rw [pow_add rho _ (128*15),pow_mul rho 128 15,rho_unit,
    pow_add rho _ (172*m),pow_mul rho _ 2,pow_add rho (10*k),pow_mul rho 42] at hu
  unfold squareBill massBill charge taper
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hu]

theorem taperRatio : rho^42 ≤ 7/8 := by
  have hr := rho_pos
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ (0:ℕ)) (by norm_num)
  have h := pow_le_pow_of_le_one hr.le rho_lt.le (by decide : 128 ≤ 42*4)
  rw [rho_unit,pow_mul] at h
  exact h.trans (by norm_num)

#print axioms room
#print axioms bill
#print axioms taperRatio

end EHReflect.Resolution.Beta
