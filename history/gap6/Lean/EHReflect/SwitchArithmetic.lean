import EHReflect.Statement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! With log-prime weights the switching identity is algebraically exact, including
the test factors of both lists. -/
noncomputable section
namespace EHReflect

def switchWindow (d : ℝ) := d*(1-3*d)

theorem switchWindow_eq (d : ℝ) :
    (∫ t in d..2*d, (1-2*t : ℝ)) = switchWindow d := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t - t^2) (1-2*x) x := by
    convert (hasDerivAt_id' x).sub ((hasDerivAt_id' x).pow 2) using 1
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((continuous_const.sub (continuous_const.mul continuous_id')).intervalIntegrable _ _)]
  unfold switchWindow
  ring

theorem switchWindow_bounds {d : ℝ} (hd : 0 < d) (h : d ≤ 1/12) :
    0 < switchWindow d ∧ 3*d/4 ≤ switchWindow d ∧ switchWindow d ≤ d ∧
    d/switchWindow d ≤ 4/3 := by
  unfold switchWindow
  have h' : 0 < d*(1-3*d) := mul_pos hd (by linarith)
  rw [div_le_iff₀ h']
  exact ⟨h',by nlinarith,by nlinarith,by nlinarith⟩

theorem switch_logs (L a p q : ℝ) :
    a*(p/L)*(q/L)*(1-2*(p/L)) = q*(p/L)*(1-2*(p/L))*(a/L) := by ring

theorem switch_exact (L : ℝ) (a p q : ℕ) (W : ℝ) :
    Real.log a * (Real.log p/L)*(Real.log q/L)*(1-2*(Real.log p/L))*W =
    Real.log q * (Real.log p/L)*(1-2*(Real.log p/L))*(Real.log a/L)*W :=
  congrArg (·*W) (switch_logs _ _ _ _)

theorem switch_unique {p q r s : ℕ} (hp : p.Prime)
    (hr : r.Prime) (hs : s.Prime) (h₁ : p < q) (h₂ : r < s) (he : p*q = r*s) :
    p = r ∧ q = s := by
  have hdiv : p ∣ r*s := he ▸ dvd_mul_right p q
  have eq : p = r := by
    rcases hp.dvd_mul.mp hdiv with h|h
    · exact (Nat.prime_dvd_prime_iff_eq hp hr).mp h
    · have hps := (Nat.prime_dvd_prime_iff_eq hp hs).mp h
      rw [← hps, mul_comm r] at he
      have := Nat.eq_of_mul_eq_mul_left hp.pos he
      omega
  rw [← eq] at he
  exact ⟨eq,Nat.eq_of_mul_eq_mul_left hp.pos he⟩

#print axioms switchWindow_eq
#print axioms switch_exact
#print axioms switch_unique
end EHReflect
