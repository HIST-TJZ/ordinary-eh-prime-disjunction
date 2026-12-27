import EHReflect.TiltCert
import EHReflect.TiltContract

/-! A three-fold power of two suffices for the denominator of the gap to level one. -/
noncomputable section
namespace EHReflect.Resolution.Tilt
open Filter Topology MeasureTheory Limit Four Arithmetic Path Finset Set Tower

open StandardProblem

variable {j k J L r i d e : ℕ}

theorem stepEq (d : ℕ) : stepIndex (2^d) = 2^(2^(9+d*660)) := by
  rw [stepIndex,micro,← pow_mul,← pow_mul,pow_add]
  congr 1
  ring

theorem inflate (d : ℕ) {e : ℕ} (h : 10+d*660 ≤ e) :
    2*stepIndex (2^d)+2 ≤ 2^(2^e) := by
  have hd : 2 ≤ (2:ℕ)^(9+d*660) :=
    le_trans (by decide : 2 ≤ (2:ℕ)^9)
      (pow_le_pow_right₀ (by decide) (Nat.le_add_right 9 _))
  have hh : 2^(9+d*660)+2 ≤ (2:ℕ)^e := by
    refine le_trans ?_ (pow_le_pow_right₀ (by decide) (by omega : 9+d*660+1 ≤ e))
    rw [pow_succ]
    omega
  have hp : 1 ≤ (2:ℕ)^(2^(9+d*660)) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [stepEq]
  refine le_trans ?_ (pow_le_pow_right₀ (by decide) hh)
  rw [pow_add (2:ℕ) (2^(9+d*660)) 2]
  omega

theorem Size.level (h : Size L r i d) (f : Front j k J L) :
    FixedResult (thresholdAt (stepIndex (2^d))) :=
  thresholdAt_result explicitCosts (h.refutation f Arithmetic.Label anchor)

theorem Size.sufficient (h : Size L r i d) (f : Front j k J L) (he : 10+d*660 ≤ e) :
    FixedResult (1 - 1/((2^(2^e):ℕ):ℝ)) :=
  enlarge (inflate d he) (h.level f)

theorem front : Front 2450678912 797056 31858831896 66168342713 := by
  exact ⟨by decide,by decide,⟨19145929,by decide,by decide⟩,
    ⟨6227,by decide,by decide⟩,by decide,by decide⟩

theorem selection : Size 66168342713 595515090517 68 (144*2^69) := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem triple_result : FixedResult tripleLevel :=
  selection.sufficient front (e:=2^86) (by decide)

theorem triple_theta (he : ThetaAt tripleLevel) : CentralPair ∧ GapOrSums :=
  triple_result.2.2 _ le_rfl triple_result.2.1 (Or.inl he)

theorem triple_psi (he : PsiAt tripleLevel) : CentralPair ∧ GapOrSums :=
  triple_result.2.2 _ le_rfl triple_result.2.1 (Or.inr he)

#print axioms front
#print axioms selection
#print axioms triple_result
#print axioms triple_theta
#print axioms triple_psi

end EHReflect.Resolution.Tilt
