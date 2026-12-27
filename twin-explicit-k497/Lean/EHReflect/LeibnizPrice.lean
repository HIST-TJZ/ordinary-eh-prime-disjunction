import EHReflect.LeibnizTable
import EHReflect.SharpSecond

/-! A sixth-order jet with its first two orders charged by the direct calculus estimates. -/
noncomputable section
namespace EHReflect.Resolution.Leibniz
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open Sharp

theorem denomJet (n : ℕ) : Jet univ n (atomPrice n 0+atomPrice n 0) den := by
  have hf := glue_jet n
  have hg : Jet univ n (atomPrice n 0) (fun x => expNegInvGlue (1-x)) := by
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using
      hf.affine_global (le_refl 1) (by norm_num : |(-1:ℝ)| ≤ 1) 1 univ
  exact hf.add hg

theorem atomD (i : ℕ) (x : ℝ) : |D i expNegInvGlue x| ≤ atomCap i := by
  match i with
  | 0 => simpa [D,atomCap,atomPrice] using individual (glue_jet 0) x
  | 1 =>
    change |deriv expNegInvGlue x| ≤ 1
    rw [(glue x).deriv,abs_of_nonneg (glue_slope x).1]
    exact (glue_slope x).2
  | 2 =>
    change |deriv (deriv expNegInvGlue) x| ≤ 5
    rw [show deriv expNegInvGlue = atom 2 by funext t;exact (glue t).deriv,
      (glue_second x).deriv]
    exact glue_curve x
  | k+3 => exact individual (glue_jet (k+3)) x

theorem denD (i : ℕ) (x : ℝ) : |D i den x| ≤ denCap i := by
  match i with
  | 1 =>
    change |deriv den x| ≤ 2*1
    rw [(den_deriv x).deriv]
    exact (alt_bound x).trans (by norm_num)
  | 2 =>
    change |deriv (deriv den) x| ≤ 2*5
    rw [show deriv den = alt by funext t;exact (den_deriv t).deriv,(alt_deriv x).deriv,both]
    exact (abs_add_le _ _).trans (by linarith only [glue_curve x,glue_curve (1-x)])
  | 0 => exact (individual (denomJet 0) x).trans (by norm_num [denCap,atomCap,atomPrice])
  | k+3 =>
    rw [denCap,two_mul,atomCap]
    exact individual (denomJet (k+3)) x

theorem smoothTower : HasTower Real.smoothTransition :=
  tower fun i => ⟨_,transition i⟩

theorem transitionD (n : ℕ) (hn : n ≤ 6) (x : ℝ) :
    |D n Real.smoothTransition x| ≤ quotCap n := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hl : 3 ≤ n
    · have h : (fun t => den t*Real.smoothTransition t) = expNegInvGlue := by
        funext t
        rw [mul_comm]
        exact div_mul_cancel₀ _ (den_pos t).ne'
      exact divideStep (tower fun i => ⟨_,denomJet i⟩) smoothTower h
        (fun t => (den_pos t).ne') glue_denom denD atomD
        (fun i hi y => ih i hi (by omega) y) (sufficientCost hl hn) x
    have h : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases h with rfl|rfl|rfl
    · change |Real.smoothTransition x| ≤ 1
      rw [abs_of_nonneg (Real.smoothTransition.nonneg x)]
      exact Real.smoothTransition.le_one x
    · exact Sharp.slope x
    · exact second_bound x

theorem precise (n : ℕ) (hn : n ≤ 6) : Jet univ n (quotCap n) Real.smoothTransition :=
  uniform smoothTower (costNN hn) (fun i hi x =>
    (transitionD i (hi.trans hn) x).trans (costMono hi hn))

#print axioms denomJet
#print axioms atomD
#print axioms denD
#print axioms smoothTower
#print axioms transitionD
#print axioms precise

end EHReflect.Resolution.Leibniz
