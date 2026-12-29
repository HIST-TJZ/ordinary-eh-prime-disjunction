import EHReflect.K91Theorem
open EHReflect StandardProblem Filter Topology
#print EHReflect.thetaAP
#print EHReflect.err
#print EHReflect.maxErr
#print EHReflect.moduli
#print EHReflect.EHAt
#print EHReflect.OrdinaryEH
#print StandardProblem.ThetaAt
#print StandardProblem.PsiAt
#print EHReflect.GapTwo
#print EHReflect.Goldbach
#print StandardProblem.BothSides
#print StandardProblem.AllEvenNear
#print EHReflect.Arithmetic.Frozen91.eventual_not_bad91
#print EHReflect.Arithmetic.Frozen91.fixed_gap2_91
#print axioms EHReflect.Arithmetic.Frozen91.eventual_not_bad91
#print axioms EHReflect.Arithmetic.Frozen91.fixed_gap2_91
example : ∀ {θ : ℝ}, 1 - 1 / ((2 ^ 91 : ℕ) : ℝ) ≤ θ → θ < 1 →
    (ThetaAt θ ∨ PsiAt θ) → GapTwo ∨ BothSides ∧ AllEvenNear :=
  @EHReflect.Arithmetic.Frozen91.fixed_gap2_91
example (he : OrdinaryEH) : GapTwo ∨ BothSides ∧ AllEvenNear := by
  exact StandardProblem.strengthen (disjunction_of_eventually_not_bad
    (EHReflect.Arithmetic.Frozen91.eventual_not_bad91 (he _ (by norm_num))))
