import EHReflect.OneConclusion

namespace StandardProblem
open EHReflect
def BothSides : Prop := ∃ M, ∀ N ≥ M, 6 ∣ N →
    (Goldbach (N-2) ∨ Goldbach N) ∧ (Goldbach N ∨ Goldbach (N+2))

def AllEvenNear : Prop :=
    ∃ M, ∀ N ≥ M, 2 ∣ N → ∃ G, Goldbach G ∧ G ≤ N+2 ∧ N ≤ G+2

theorem adjacent_both (h : AdjacentGoldbach) : BothSides := by
  obtain ⟨M,hM⟩ := h
  refine ⟨M+2,?_⟩
  intro N hN h6
  have hb₀ : GoodBase N := by unfold GoodBase; omega
  have hb₄ : GoodBase (N-2) := by unfold GoodBase; omega
  refine ⟨?_,hM N (by omega) hb₀⟩
  simpa only [show N-2+2=N by omega] using hM (N-2) (by omega) hb₄

theorem adjacent_near (h : AdjacentGoldbach) : AllEvenNear := by
  obtain ⟨M,hM⟩ := h
  refine ⟨M+2,?_⟩
  intro N hN h2
  by_cases he : GoodBase N
  · rcases hM N (by omega) he with h|h
    · exact ⟨N,h,by omega,by omega⟩
    · exact ⟨N+2,h,by omega,by omega⟩
  · unfold GoodBase at he
    have hm : N % 6 = 2 := by omega
    have hb : GoodBase (N-2) := by unfold GoodBase; omega
    rcases hM (N-2) (by omega) hb with h|h
    · exact ⟨N-2,h,by omega,by omega⟩
    · exact ⟨N,(by simpa only [show N-2+2=N by omega] using h),by omega,by omega⟩

theorem strengthen (h : GapOrSums) : GapTwo ∨ (BothSides ∧ AllEvenNear) := by
  rcases h with h|h
  · exact Or.inl h
  · exact Or.inr ⟨adjacent_both h,adjacent_near h⟩

theorem theta_both_sides (h : ThetaEH) : GapTwo ∨ (BothSides ∧ AllEvenNear) :=
  strengthen (theta_gap_or_sums h)
theorem psi_both_sides (h : PsiEH) : GapTwo ∨ (BothSides ∧ AllEvenNear) :=
  strengthen (psi_gap_or_sums h)

theorem fixed_both_sides {θ : ℝ} (hl : EHReflect.Resolution.exponent ≤ θ) (hu : θ < 1)
    (h : ThetaAt θ ∨ PsiAt θ) : GapTwo ∨ (BothSides ∧ AllEvenNear) :=
  strengthen ((EHReflect.Resolution.fixed_result.2.2 θ hl hu h).2)

#print axioms theta_both_sides
#print axioms psi_both_sides
#print axioms fixed_both_sides
end StandardProblem
