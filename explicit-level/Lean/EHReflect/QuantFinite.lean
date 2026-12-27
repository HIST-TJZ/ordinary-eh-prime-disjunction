import EHReflect.QuantRear
import EHReflect.ResolutionCutoff

/-! An explicit finite certificate schema for the positive-row
obstruction. All widths and error margins are specified in advance. -/
noncomputable section
namespace EHReflect.Resolution
open Filter Topology MeasureTheory Limit Moments Set Path Arithmetic

variable {β : Type*} {u : Ultrafilter ℕ} {T : Tables β} {δ : ℝ} {r : Rates}
    {m p j k J n : ℕ} {t τ ρ M H : ℝ}

structure RanksBudget (r : Rates) (ρ : ℝ) (m p : ℕ) (t τ : ℝ) : Prop where
  m_ge : 2 ≤ m
  p_ge : 2 ≤ p
  pos : 0 < ρ
  lt : ρ < 1
  t_pos : 0 < t
  t_le : t ≤ 1
  τ_pos : 0 < τ
  τ_le : τ ≤ 1/64
  fine : width p ≤ τ
  rough : 2*band m ≤ ρ/400
  ranks : 50*changeWidth m*(maxRank ρ:ℝ) ≤ 1
  moment : evenCost r.A ρ * rad m ≤ room ρ
  branch : plainBill r m p t τ ≤ room ρ * switchWindow (band m)

theorem RanksBudget.pay (h : RanksBudget r ρ m p t τ)
    (he : Evidence u r δ T) (hd : δ ≤ width m) (hd' : δ ≤ width p) :
    PaidEven u T m ρ := by
  intro s n hn ho
  obtain ⟨a,ha⟩ := front_exists he s h.m_ge hd
  obtain ⟨c,hc⟩ := rear_exists he h.m_ge hd ha
  have hm := h.m_ge
  have hp := he.rear s m (at_step hm)
  have h₀ : width m ≤ ρ/2 := by linarith only [width_band hm,h.rough,h.pos]
  have h₁ : Four.rankFactor n ≤ (maxRank ρ:ℝ) := by
    rw [Four.rankFactor]
    exact_mod_cast (show n+1 ≤ maxRank ρ from hn)
  have h₂ := (mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 50) (change_pos hm).le)).trans h.ranks
  refine pay_mass hm h.pos h.lt h₀ hn hp.pos (hc.family.product hp.unit (change_pos hm) h₂) ?_
  have hi := pay_plain he hm h.p_ge hd' h.τ_pos h.τ_le h.fine h.t_pos h.t_le ha
  have hj := (switchWindow_bounds (band_pos hm) (band_limit hm)).1
  exact (even_bound hm ha hc hn ho).trans
    (add_le_add h.moment ((div_le_iff₀ hj).mpr (hi.trans h.branch)))

structure Certificate (r : Rates) (n : ℕ) (M H : ℝ) (j k J m p : ℕ) (t τ : ℝ) : Prop where
  rank : RanksBudget r (gap j k J) m p t τ
  n_ge : 64 ≤ n
  first : rad n ≤ width m
  second : rad n ≤ width p
  gain : Four.GainCost M
  fourth : Four.FourthTest (Q (Four.approximant k)) H
  j_cost : Four.charge (200*r.A) M H j ≤ 1/8
  k_cost : Four.charge (200*r.A) M 1 k ≤ 1/8
  J_cost : 8*Four.dy J*r.pairCost j k ≤ 1/8

theorem Certificate.refutes (h : Certificate r n M H j k J m p t τ)
    (β : Type*) (u : Ultrafilter ℕ) : Refutes β u r n := by
  refine ⟨h.n_ge,?_⟩
  intro T he
  have hd : rad n ≤ gap j k J / 400 :=
    h.first.trans ((width_band h.rank.m_ge).trans
      (by linarith only [h.rank.rough,band_pos h.rank.m_ge]))
  exact tested_contradiction he (at_step h.rank.m_ge) hd h.rank.rough h.J_cost
    (h.rank.pay he h.first h.second) h.gain h.fourth h.j_cost h.k_cost

#print axioms RanksBudget.pay
#print axioms Certificate.refutes
end EHReflect.Resolution
