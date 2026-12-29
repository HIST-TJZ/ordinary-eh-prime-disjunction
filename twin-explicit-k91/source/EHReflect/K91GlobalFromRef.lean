import EHReflect.K91BothDeficitsShared
import EHReflect.K91OppActualFinal
import EHReflect.K91LocalContradiction
import EHReflect.GapTwoK91Logic
import EHReflect.QuantLevel
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments
open Resolution Resolution.K91Hybrid StandardProblem

/-- Exact global gluing. The explicitly displayed residual reference cap is
    the sole remaining analytic interface; it is not assumed in the final theorem. -/
theorem eventual_not_bad_from_ref91
    (he : EHAt (2^91))
    (hRef : Mask91.clippedRef tau qH ≤ (5/10^13)/b+32/10^11) :
    ∀ᶠ N : ℕ in atTop, ¬ Bad N := by
  by_contra hn
  have hh : ∀ M : ℕ, ∃ N : ℕ, M≤N ∧ Bad N := by
    intro M
    by_contra! hm
    exact hn (eventually_atTop.mpr ⟨M,hm⟩)
  choose S hS hBad using hh
  have ht : Tendsto S anchor atTop :=
    (tendsto_atTop_mono hS tendsto_id).mono_left (Ultrafilter.of_le _)
  have hX : ∀ᶠ i in (anchor:Filter ℕ),GoodBase (S i) :=
    Eventually.of_forall fun i=>(hBad i).1
  obtain ⟨a0,a1,B,ha0,ha1,hB,hdef0,hdef1,hcost⟩ :=
    both_deficit_actual91 he ht hX (Eventually.of_forall hBad) hRef
  exact local_contradiction91 he ht hX ha0 ha1 hB hdef0 hdef1
    rearDelta_nn91 hcost (opponent_actual91 he ht hBad)

theorem fixed_gap2_from_ref91
    (hRef : Mask91.clippedRef tau qH ≤ (5/10^13)/b+32/10^11)
    {θ : ℝ} (hl : 1-1/((2^91:ℕ):ℝ)≤θ) (hu : θ<1)
    (h : ThetaAt θ ∨ PsiAt θ) :
    GapTwo ∨ (StandardProblem.BothSides ∧ StandardProblem.AllEvenNear) := by
  let n : ℕ := 2^90-1
  have hn : level n=2^91 := by norm_num [n,level]
  have hth : thresholdAt n=1-1/((2^91:ℕ):ℝ) := by
    norm_num [thresholdAt,n,level]
  have hl' : thresholdAt n≤θ := by rwa [hth]
  have he := thresholdAt_level n hl' (h.elim id ((Psi.level_iff hu).mpr))
  rw [hn] at he
  exact StandardProblem.strengthen (disjunction_of_eventually_not_bad (eventual_not_bad_from_ref91 he hRef))
#print axioms eventual_not_bad_from_ref91
#print axioms fixed_gap2_from_ref91
end EHReflect.Arithmetic.Frozen91
