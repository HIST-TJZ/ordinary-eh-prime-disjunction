import EHReflect.K497CapTable
import EHReflect.K497AtomBox1
import EHReflect.K497AtomBox2
import EHReflect.K497AtomBox3
import EHReflect.K497AtomBox4
import EHReflect.K497AtomBox5
import EHReflect.K497AtomBox6
import EHReflect.K497AtomBox7
import EHReflect.K497AtomBox8
import EHReflect.K497AtomBox9
import EHReflect.K497AtomBox10
import EHReflect.K497AtomBox11
import EHReflect.K497AtomBox12
import EHReflect.K497AtomBox13
import EHReflect.K497AtomBox14
import EHReflect.K497AtomBox15
import EHReflect.K497AtomBox16
import EHReflect.K497AtomBox17
import EHReflect.K497AtomBox18
import EHReflect.K497AtomBox19
import EHReflect.K497AtomBox20
import EHReflect.K497AtomBox21
import EHReflect.K497AtomBox22
import EHReflect.K497AtomBox23
import EHReflect.K497AtomBox24
import EHReflect.K497AtomBox25
import EHReflect.K497AtomBox26
import EHReflect.K497AtomBox27
import EHReflect.K497AtomBox28
import EHReflect.K497AtomBox29
import EHReflect.K497AtomBox30
import EHReflect.K497AtomBox31
import EHReflect.K497AtomBox32
import EHReflect.K497AtomBox33
import EHReflect.K497AtomBox34
import EHReflect.K497AtomBox35
import EHReflect.K497AtomBox36
import EHReflect.K497AtomBox37
import EHReflect.K497AtomBox38
import EHReflect.K497AtomBox39
noncomputable section
namespace EHReflect.Resolution.K497
open Leibniz Radius Real
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
theorem highAtomD (n : ℕ) (x : ℝ) : |D n expNegInvGlue x|≤highAtom n := by
  by_cases hn : n≤39
  · rw [highAtom,if_pos hn]
    interval_cases n
    · norm_num [atomNat]
      change |D 0 expNegInvGlue x|≤1
      exact (atomD 0 x).trans (by norm_num [atomCap,atomPrice])
    · norm_num [atomNat]
      exact_mod_cast atomBound1 x
    · norm_num [atomNat]
      exact_mod_cast atomBound2 x
    · norm_num [atomNat]
      exact_mod_cast atomBound3 x
    · norm_num [atomNat]
      exact_mod_cast atomBound4 x
    · norm_num [atomNat]
      exact_mod_cast atomBound5 x
    · norm_num [atomNat]
      exact_mod_cast atomBound6 x
    · norm_num [atomNat]
      exact_mod_cast atomBound7 x
    · norm_num [atomNat]
      exact_mod_cast atomBound8 x
    · norm_num [atomNat]
      exact_mod_cast atomBound9 x
    · norm_num [atomNat]
      exact_mod_cast atomBound10 x
    · norm_num [atomNat]
      exact_mod_cast atomBound11 x
    · norm_num [atomNat]
      exact_mod_cast atomBound12 x
    · norm_num [atomNat]
      exact_mod_cast atomBound13 x
    · norm_num [atomNat]
      exact_mod_cast atomBound14 x
    · norm_num [atomNat]
      exact_mod_cast atomBound15 x
    · norm_num [atomNat]
      exact_mod_cast atomBound16 x
    · norm_num [atomNat]
      exact_mod_cast atomBound17 x
    · norm_num [atomNat]
      exact_mod_cast atomBound18 x
    · norm_num [atomNat]
      exact_mod_cast atomBound19 x
    · norm_num [atomNat]
      exact_mod_cast atomBound20 x
    · norm_num [atomNat]
      exact_mod_cast atomBound21 x
    · norm_num [atomNat]
      exact_mod_cast atomBound22 x
    · norm_num [atomNat]
      exact_mod_cast atomBound23 x
    · norm_num [atomNat]
      exact_mod_cast atomBound24 x
    · norm_num [atomNat]
      exact_mod_cast atomBound25 x
    · norm_num [atomNat]
      exact_mod_cast atomBound26 x
    · norm_num [atomNat]
      exact_mod_cast atomBound27 x
    · norm_num [atomNat]
      exact_mod_cast atomBound28 x
    · norm_num [atomNat]
      exact_mod_cast atomBound29 x
    · norm_num [atomNat]
      exact_mod_cast atomBound30 x
    · norm_num [atomNat]
      exact_mod_cast atomBound31 x
    · norm_num [atomNat]
      exact_mod_cast atomBound32 x
    · norm_num [atomNat]
      exact_mod_cast atomBound33 x
    · norm_num [atomNat]
      exact_mod_cast atomBound34 x
    · norm_num [atomNat]
      exact_mod_cast atomBound35 x
    · norm_num [atomNat]
      exact_mod_cast atomBound36 x
    · norm_num [atomNat]
      exact_mod_cast atomBound37 x
    · norm_num [atomNat]
      exact_mod_cast atomBound38 x
    · norm_num [atomNat]
      exact_mod_cast atomBound39 x
  · rw [highAtom,if_neg hn]
    exact atomD _ _
theorem highDenD (n : ℕ) (x : ℝ) : |D n Sharp.den x|≤highDen n := by
  by_cases hn : n≤39
  · rw [highDen,if_pos hn]
    by_cases hn1 : n=1
    · subst n
      simpa [denNat] using den_first_one x
    rw [den_nat_two hn hn1,Nat.cast_mul,Nat.cast_ofNat,exactDenD]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    have h1 := highAtomD n x
    have h2 := highAtomD n (1-x)
    rw [highAtom,if_pos hn] at h1 h2
    linarith only [h1,h2]
  · rw [highDen,if_neg hn]
    exact denD _ _
theorem transition39 (n : ℕ) (hn : n≤39) (x : ℝ) :
    |D n Real.smoothTransition x|≤qBound n := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h : n≤2
    · interval_cases n
      · norm_num [qBound,qNat,D]
        exact abs_le.mpr ⟨by linarith [Real.smoothTransition.nonneg x],Real.smoothTransition.le_one x⟩
      · simpa [qBound,qNat] using Sharp.slope x
      · simpa [qBound,qNat] using ABudget.secondGlobal13 x
    have he : (fun t=>Sharp.den t*Real.smoothTransition t)=expNegInvGlue := by
      funext t
      rw [mul_comm]
      exact div_mul_cancel₀ _ (Sharp.den_pos t).ne'
    exact divideStepFive (tower fun n=>⟨_,denomJet n⟩) smoothTower he
      (fun t=>(Sharp.den_pos t).ne') denom_inv_five highDenD highAtomD
      (fun i hi y=>ih i hi (by omega) y) (highPay (by omega) hn) x
#print axioms transition39
end EHReflect.Resolution.K497
