import EHReflect.BetaCharge

/-! The two tails of the geometric envelope are summable uniformly in the center. -/
noncomputable section
namespace EHReflect.Resolution.Beta
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

theorem taperSum (a : ℕ) :
    ∃ c : ℝ, HasSum (taper a) c ∧ c + 8*(rho^42)^(a+1) ≤ 16 := by
  have hr := rho_pos
  have hn : 0 ≤ rho^42 := by positivity
  have hl : rho^42 < 1 := taperRatio.trans_lt (by norm_num)
  induction a with
  | zero =>
    refine ⟨(1-rho^42)⁻¹,?_,?_⟩
    · rw [show taper 0 = fun n => (rho^42)^n by funext i;simp [taper]]
      exact hasSum_geometric_of_lt_one hn hl
    · have hi : (1-rho^42)⁻¹ ≤ 8 := by
        rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hl)]
        linarith only [taperRatio]
      norm_num
      linarith only [hi,taperRatio]
  | succ a ih =>
    obtain ⟨c,hc,hu⟩ := ih
    refine ⟨(rho^42)^(a+1)+c,?_,?_⟩
    · have hs : (fun i => taper (a+1) (i+1)) = taper a := by
        funext i
        simp [taper]
      have hz : taper (a+1) 0 = (rho^42)^(a+1) := by simp [taper]
      have ht : HasSum (fun i => taper (a+1) (i+1)) c := hs.symm ▸ hc
      have he := (hasSum_nat_add_iff (f:=taper (a+1)) 1).mp ht
      simpa only [sum_range_one,hz,add_comm c] using he
    · have h := mul_le_mul_of_nonneg_left taperRatio (by positivity : 0 ≤ (rho^42)^(a+1))
      rw [pow_succ _ (a+1)]
      linarith only [hu,h]

def due (k : ℕ) := (2:ℝ)^40*rho^(10*k)

theorem chargeSum (k : ℕ) : ∃ c : ℝ, HasSum (charge k) c ∧ c ≤ due k := by
  obtain ⟨c,hc,hu⟩ := taperSum (k+9)
  have hr := rho_pos
  have h : c ≤ 16 := by linarith only [hu,show 0 ≤ 8*(rho^42)^(k+9+1) by positivity]
  refine ⟨_,hc.mul_left ((2:ℝ)^36*rho^(10*k)),?_⟩
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^36*rho^(10*k))).trans_eq
    (by unfold due;ring)

#print axioms taperSum
#print axioms chargeSum

end EHReflect.Resolution.Beta
