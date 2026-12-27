import EHReflect.TiltRemainder

/-! The rank cutoff only enters the product lower bound. Retain both original parity and the smaller roughness cutoff. -/
noncomputable section
namespace EHReflect.Resolution.Tilt
open Filter Topology MeasureTheory Limit Four Arithmetic Path Finset Set Tower

variable {β : Type*} {u : Ultrafilter ℕ} {T : Tables β} {cst : Rates}
    {ρ α δ t τ : ℝ} {r n m p j k J : ℕ}

def OnlyLow (u : Ultrafilter ℕ) (T : Tables β) (m : ℕ) (ρ α : ℝ) (r : ℕ) :=
  ∀ s : Bool, Low u (T.switched m) (choice s) ρ α r

theorem lowPaid (h : RanksBudget cst α m p t τ)
    (hw : Window ρ α r) (hb : 2*Path.band m ≤ ρ/400)
    (he : Evidence u cst δ T) (hd : δ ≤ Path.width m) (hd' : δ ≤ Path.width p) :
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
  have hi := pay_plain he hm h.p_ge hd' h.τ_pos h.τ_le h.fine h.t_pos h.t_le ha
  have hj := (switchWindow_bounds (Path.band_pos hm) (band_limit hm)).1
  exact (even_bound hm ha hc hz ho).trans
    (add_le_add h.moment ((div_le_iff₀ hj).mpr (hi.trans h.branch)))

theorem retained (he : Evidence u cst δ T) (hm : 2 ≤ m)
    (hw : Window (gap j k J) α r)
    (hd : δ ≤ gap j k J/400) (hb : 2*Path.band m ≤ gap j k J/400)
    (ht : 8*dy J*cst.pairCost j k ≤ 1/8)
    (hx : priceHigh cst.A (gap j k J) r ≤ 1/16)
    (ha : OnlyLow u T m (gap j k J) α r) :
    ∀ᶠ i in (u : Filter ℕ),
      3/8 ≤ (trim (gap j k J) (T.switched m i)).eval (mixed j k) := by
  have hs := at_step hm
  have hp := (he.rear false m hs).pos
  have hf : unitRows u (T.switched m) first := (he.rear false m hs).unit
  have hl : unitRows u (T.switched m) last := (he.rear true m hs).unit
  have h₁ := lowCost hw.pos hw.acc hw.cap hp hf (ha false)
  have h₂ := lowCost hw.pos hw.acc hw.cap hp hl (ha true)
  have h₃ := high_estimate he false hm hw.pos hw.small.le hd hb r
  have h₄ := high_estimate he true hm hw.pos hw.small.le hd hb r
  have hl' : gap j k J/400 ≤ edge j k := by linarith only [hw.pos,gap_le j k J]
  have hd' := hd.trans hl'
  have hb' := hb.trans hl'
  filter_upwards [hp,h₁,h₂,h₃,h₄,he.smallPair j k hd' m hs hb' J,
    (he.main j k hd' m hs hb').eventually (lt_mem_nhds (by norm_num : (7:ℝ)/8 < 1))]
      with i hi h₁i h₂i h₃i h₄i hsi hmi
  have hq := (mul_le_mul_of_nonneg_left (add_le_add h₁i h₂i)
    (maxMixed_pos α).le).trans_eq (loss_budget hw.acc)
  have hε := (remainder hw.cap hi j k J).trans
    (add_le_add (add_le_add (hsi.trans ht) hq) (add_le_add (h₃i.trans hx) (h₄i.trans hx)))
  change 7/8 < (T.switched m i).eval (mixed j k) at hmi
  linarith only [hε,hmi]

#print axioms lowPaid
#print axioms retained

end EHReflect.Resolution.Tilt
