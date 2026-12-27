import EHReflect.OppositeBill

/-! The new cost of transferring from a fine width to the width of the switch. -/
noncomputable section
namespace EHReflect.Resolution.Opposite
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments

structure Budget (r : Rates) (ρ : ℝ) (m p : ℕ) (t τ b W : ℝ) : Prop where
  m_ge : 2 ≤ m
  p_ge : 2 ≤ p
  t_pos : 0 < t
  t_le : t ≤ 1
  τ_pos : 0 < τ
  τ_le : τ ≤ 1/64
  fine : width p ≤ τ
  b_pos : 0 < b
  b_le : b ≤ τ/200
  W_pos : 0 < W
  ranks : 50*changeWidth m*(maxRank ρ:ℝ) ≤ 1
  moment : evenCost r.A ρ * rad m ≤ room ρ
  branch : plain r m p t τ b W ≤ room ρ * switchWindow (band m)
variable {β : Type*} {u : Ultrafilter ℕ} {T : Tables β} {cst : Rates}
    {ρ α δ t τ b W : ℝ} {r n m p j k J : ℕ}

theorem lowPaid (h : Budget cst α m p t τ b W)
    (hw : Window ρ α r) (hb : 2*Path.band m ≤ ρ/400)
    (he : Evidence u cst δ T) (hu : Other u T cst b) (hd : δ ≤ Path.width m) (hd' : δ ≤ Path.width p) :
    OnlyLow u T m ρ α r := by
  intro s n hn ho
  obtain ⟨a,ha⟩ := front_exists he s h.m_ge hd
  obtain ⟨c,hc⟩ := rear_exists he h.m_ge hd ha
  have hm := h.m_ge
  have hp := he.rear s m (at_step hm)
  have h₀ : Path.width m ≤ ρ/2 := by linarith only [Path.width_band hm,hb,hw.pos]
  have hz := hn.trans_le hw.cap
  have h₁ : Four.rankFactor n ≤ (maxRank α:ℝ) := by
    rw [Four.rankFactor]
    exact_mod_cast (show n+1 ≤ maxRank α from hz)
  have h₂ := (mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 50) (change_pos hm).le)).trans h.ranks
  refine patchPaid hm hw h₀ hn hp.pos (hc.family.product hp.unit (change_pos hm) h₂) ?_
  have hi := payPlain he hu hm h.p_ge hd hd' h.τ_pos h.τ_le h.fine
    h.b_pos h.b_le h.W_pos h.t_pos h.t_le ha
  have hj := (switchWindow_bounds (Path.band_pos hm) (band_limit hm)).1
  exact (even_bound hm ha hc hz ho).trans
    (add_le_add h.moment ((div_le_iff₀ hj).mpr (hi.trans h.branch)))

#print axioms lowPaid

end EHReflect.Resolution.Opposite
