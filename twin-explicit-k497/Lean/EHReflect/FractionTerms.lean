import EHReflect.Words
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Translation and interval convolution of the factorial-scaled monomials. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

theorem termCont (i : ℕ) : Continuous (term i) :=
  (continuous_id'.pow i).div_const _

theorem termDeriv (i : ℕ) (x : ℝ) : HasDerivAt (term (i+1)) (term i x) x := by
  have hd := ((hasDerivAt_id' x).pow (i+1)).div_const ((i+1).factorial:ℝ)
  convert hd using 1
  simp only [term,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp
  ring

@[simp] theorem termOrigin (i : ℕ) : term (i+1) 0 = 0 := by simp [term]

theorem termInt (i : ℕ) (s : ℝ) :
    (∫ x in (0:ℝ)..s, term i x) = term (i+1) s := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => termDeriv i x)
    ((termCont _).intervalIntegrable _ _),termOrigin,sub_zero]

theorem exchange (i j : ℕ) (s : ℝ) :
    (∫ x in (0:ℝ)..s, term i x * term (j+1) (s-x)) =
      ∫ x in (0:ℝ)..s, term (i+1) x * term j (s-x) := by
  have hc (i j : ℕ) : IntervalIntegrable (fun x => term i x * term j (s-x)) volume 0 s :=
    ((termCont i).mul ((termCont j).comp (continuous_const.sub continuous_id'))).intervalIntegrable _ _
  have hd (x : ℝ) : HasDerivAt (fun y => term (i+1) y * term (j+1) (s-y))
      (term i x * term (j+1) (s-x) - term (i+1) x * term j (s-x)) x := by
    have he := (termDeriv j (s-x)).comp x ((hasDerivAt_id' x).const_sub s)
    convert (termDeriv i x).mul he using 1
    simp only [Function.comp_apply]
    ring
  have ha := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((hc i (j+1)).sub (hc (i+1) j))
  rw [intervalIntegral.integral_sub (hc i (j+1)) (hc (i+1) j),sub_self s,
    termOrigin,termOrigin,zero_mul,mul_zero,sub_zero] at ha
  exact sub_eq_zero.mp ha

theorem convolution (i j : ℕ) (s : ℝ) :
    (∫ x in (0:ℝ)..s, term i x * term j (s-x)) = term (i+j+1) s := by
  induction j generalizing i with
  | zero => simp [termInt]
  | succ j ih =>
    rw [exchange,ih,show i+1+j+1=i+(j+1)+1 by omega]

#print axioms termCont
#print axioms termDeriv
#print axioms termInt
#print axioms exchange
#print axioms convolution
end EHReflect.Fractional
