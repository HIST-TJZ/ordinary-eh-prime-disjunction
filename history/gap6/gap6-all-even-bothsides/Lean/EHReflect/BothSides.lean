import EHReflect.OneConclusion
namespace StandardProblem
open EHReflect
def AllEvenBoth : Prop := ∃ M, ∀ N ≥ M, 2 ∣ N →
    (Goldbach (N-6) ∨ Goldbach N) ∧ (Goldbach N ∨ Goldbach (N+6))
theorem adjacent_every_even (h : AdjacentGoldbach) : AllEvenBoth := by
  obtain ⟨M,hM⟩ := h
  refine ⟨M+6,?_⟩
  intro N hN h2
  refine ⟨?_,hM N (by omega) h2⟩
  simpa only [show N-6+6=N by omega] using hM (N-6) (by omega) (by omega : 2 ∣ N-6)
theorem strengthen_all_even (h : GapOrSums) : GapSix ∨ AllEvenBoth := by
  rcases h with h|h
  · exact Or.inl h
  · exact Or.inr (adjacent_every_even h)
theorem theta_all_even_both (h : ThetaEH) : GapSix ∨ AllEvenBoth :=
  strengthen_all_even (theta_gap_or_sums h)
theorem psi_all_even_both (h : PsiEH) : GapSix ∨ AllEvenBoth :=
  strengthen_all_even (psi_gap_or_sums h)
theorem fixed_all_even_both {θ : ℝ} (hl : EHReflect.Resolution.exponent ≤ θ) (hu : θ < 1)
    (h : ThetaAt θ ∨ PsiAt θ) : GapSix ∨ AllEvenBoth :=
  strengthen_all_even ((EHReflect.Resolution.fixed_result.2.2 θ hl hu h).2)
#print axioms theta_all_even_both
#print axioms psi_all_even_both
#print axioms fixed_all_even_both
end StandardProblem
