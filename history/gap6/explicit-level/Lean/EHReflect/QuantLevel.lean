import EHReflect.OneConclusion

/-! Single-exponent transfer with arbitrary predetermined rates and
explicit reciprocal precision. -/
noncomputable section
namespace EHReflect.Resolution
open Filter Finset StandardProblem

def thresholdAt (n : ℕ) := (((level n-1:ℕ):ℝ) / (level n:ℝ))

theorem thresholdAt_bounds (n : ℕ) : 0 < thresholdAt n ∧ thresholdAt n < 1 := by
  have h : 2 ≤ level n := Nat.le_add_left _ _
  have hp : (0:ℝ) < level n := by exact_mod_cast (show 0 < level n by omega)
  exact ⟨div_pos (by exact_mod_cast (show 0 < level n-1 by omega)) hp,
    (div_lt_one hp).mpr (by exact_mod_cast (show level n-1 < level n by omega))⟩

theorem thresholdAt_level (n : ℕ) {θ : ℝ} (hl : thresholdAt n ≤ θ)
    (he : ThetaAt θ) : EHAt (level n) := by
  intro A
  obtain ⟨C,hC,M,hM⟩ := he A
  refine ⟨C,hC,eventually_atTop.mpr ⟨max 2 M,?_⟩⟩
  intro X hX
  have hp : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hs : moduli X (level n) ⊆ moduliAt X θ := by
    rw [moduli_eq_real X (show 2 ≤ level n from Nat.le_add_left _ _)]
    intro q hq
    obtain ⟨ha,hb⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨ha,hb.trans (Real.rpow_le_rpow_of_exponent_le hp.le hl)⟩
  apply (le_div_iff₀ (pow_pos (Real.log_pos hp) A)).mp
  exact (sum_le_sum_of_subset_of_nonneg hs
    (fun q _ _ => maxErr_nonneg X q)).trans (hM X (by omega))

theorem thresholdAt_result (c : Costs) {n : ℕ} (hr : Refutes Arithmetic.Label anchor c.rates n) :
    FixedResult (thresholdAt n) := by
  obtain ⟨hp,hq⟩ := thresholdAt_bounds n
  refine ⟨hp,hq,?_⟩
  intro θ hl hu he
  have h := thresholdAt_level n hl (he.elim id ((Psi.level_iff hu).mpr))
  have hx := eventually_of_refutes (c:=c) hr h
  refine ⟨?_,disjunction_of_eventually_not_bad hx⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp hx
  refine ⟨M,?_⟩
  intro N hn hd
  by_contra hh
  exact hM N hn ⟨hd,fun n h hp => hh ⟨n,h.1,h.2,hp⟩⟩

theorem thresholdAt_one (n : ℕ) : thresholdAt n = 1 - 1/((2:ℝ)*n+2) := by
  have hl : 1 ≤ level n := le_trans (by decide : 1 ≤ 2) (Nat.le_add_left _ _)
  rw [thresholdAt,Nat.cast_sub hl,level]
  push_cast
  field_simp

#print axioms thresholdAt_result
end EHReflect.Resolution
