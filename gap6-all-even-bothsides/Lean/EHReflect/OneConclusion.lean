import EHReflect.OneBoard
import EHReflect.OneContract

/-! One fixed threshold chosen by the abstract positive-row
obstruction, independently of EH. It is not a numerical evaluation. -/
noncomputable section
namespace EHReflect.Resolution
open Filter Finset StandardProblem

theorem eventually_of_refutes {c : Costs} {n : ℕ} (hr : Refutes Arithmetic.Label anchor c.rates n)
    (he : EHAt (level n)) : ∀ᶠ N : ℕ in atTop, ¬ Bad N := by
  by_contra hn
  have hh : ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ Bad N := by
    intro M
    by_contra! hm
    exact hn (eventually_atTop.mpr ⟨M,hm⟩)
  choose S hS bad using hh
  have htop : Tendsto S anchor atTop :=
    (tendsto_atTop_mono hS tendsto_id).mono_left (Ultrafilter.of_le _)
  exact hr.2 _ (from_boards c hr.1 he htop bad)

theorem result_at_index (he : EHAt (level index)) : CentralPair ∧ GapOrSums := by
  have hx := eventually_of_refutes (c:=constants) refutation he
  refine ⟨?_,disjunction_of_eventually_not_bad hx⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp hx
  refine ⟨M,?_⟩
  intro N hn hd
  by_contra hh
  exact hM N hn ⟨hd,fun n h hp => hh ⟨n,h.1,h.2,hp⟩⟩

def exponent : ℝ := (((level index-1:ℕ):ℝ) / (level index:ℝ))

theorem level_two : 2 ≤ level index := Nat.le_add_left _ _

theorem exponent_pos : 0 < exponent := by
  have h := level_two
  exact div_pos (by exact_mod_cast (show 0 < level index-1 by omega))
    (by exact_mod_cast (show 0 < level index by omega))

theorem exponent_lt : exponent < 1 := by
  have h := level_two
  have hp : (0:ℝ) < level index := by exact_mod_cast (show 0 < level index by omega)
  exact (div_lt_one hp).mpr (by exact_mod_cast (show level index-1 < level index by omega))

theorem obtain_level {θ : ℝ} (hl : exponent ≤ θ)
    (he : ThetaAt θ) : EHAt (level index) := by
  intro A
  obtain ⟨C,hC,M,hM⟩ := he A
  refine ⟨C,hC,eventually_atTop.mpr ⟨max 2 M,?_⟩⟩
  intro X hX
  have hp : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hs : moduli X (level index) ⊆ moduliAt X θ := by
    rw [moduli_eq_real X level_two]
    intro q hq
    obtain ⟨ha,hb⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨ha,hb.trans (Real.rpow_le_rpow_of_exponent_le hp.le hl)⟩
  apply (le_div_iff₀ (pow_pos (Real.log_pos hp) A)).mp
  exact (sum_le_sum_of_subset_of_nonneg hs
    (fun q _ _ => maxErr_nonneg X q)).trans (hM X (by omega))

theorem fixed_result : FixedResult exponent := by
  refine ⟨exponent_pos,exponent_lt,?_⟩
  intro θ hl hu he
  apply result_at_index
  apply obtain_level hl
  exact he.elim id ((Psi.level_iff hu).mpr)

theorem fixed_theta (he : ThetaAt exponent) : CentralPair ∧ GapOrSums :=
  result_at_index (obtain_level le_rfl he)

theorem fixed_psi (he : PsiAt exponent) : CentralPair ∧ GapOrSums :=
  fixed_theta ((Psi.level_iff exponent_lt).mpr he)

#print axioms eventually_of_refutes
#print axioms result_at_index
#print axioms fixed_result
#print axioms fixed_theta
#print axioms fixed_psi
end EHReflect.Resolution
