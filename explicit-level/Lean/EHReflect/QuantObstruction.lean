import EHReflect.QuantEven

/-! A single, explicitly costed pair of mixed tests suffices once the
finite set of even ranks has been paid for. -/
noncomputable section
namespace EHReflect.Resolution
open Filter Topology MeasureTheory Limit Four Arithmetic

variable {β : Type*} {u : Ultrafilter ℕ} {T : Tables β}
    {δ ρ M H : ℝ} {r : Rates} {m j k J : ℕ}

def PaidEven (u : Ultrafilter ℕ) (T : Tables β) (m : ℕ) (ρ : ℝ) :=
  ∀ s : Bool, RankSmall u (T.switched m) (choice s) ρ (evenBudget ρ)

theorem gap_le (j k J : ℕ) : gap j k J ≤ edge j k := by
  have hb := pow_le_one₀ (dy_pos J).le (dy_le J) (n:=2)
  have hh := mul_le_of_le_one_right (edge_pos j k).le hb
  unfold gap
  linarith only [hh,edge_pos j k]

theorem retained_main (he : Evidence u r δ T)
    (hm : Step m) (hd : δ ≤ edge j k) (hb : 2*Path.band m ≤ edge j k)
    (ht : 8*dy J*r.pairCost j k ≤ 1/8) (ha : PaidEven u T m (gap j k J)) :
    ∀ᶠ i in (u : Filter ℕ), 1/2 ≤ (trim (gap j k J) (T.switched m i)).eval (mixed j k) := by
  obtain ⟨hρ,hρ'⟩ := gap_range j k J
  have hp := (he.rear false m hm).pos
  have hf : unitRows u (T.switched m) first := (he.rear false m hm).unit
  have hl : unitRows u (T.switched m) last := (he.rear true m hm).unit
  have h₁ := removed_small forwardFacing hρ hρ'.le (evenBudget_pos hρ).le hp hf (ha false)
  have h₂ := removed_small reverseFacing hρ hρ'.le (evenBudget_pos hρ).le hp hl (ha true)
  filter_upwards [hp,hf 1 one_pos,hl 1 one_pos,h₁,h₂,he.smallPair j k hd m hm hb J,
    (he.main j k hd m hm hb).eventually (lt_mem_nhds (by norm_num : (7:ℝ)/8 < 1))]
      with i hi hfi hli h₁i h₂i hsi hmi
  have hq := (mul_le_mul_of_nonneg_left (add_le_add h₁i h₂i)
    (maxMixed_pos (gap j k J)).le).trans_eq (loss_budget hρ)
  have hh := (trim_error hi hfi hli j k J).trans (add_le_add (hsi.trans ht) hq)
  change 7/8 < (T.switched m i).eval (mixed j k) at hmi
  linarith only [hh,hmi]

theorem retained_columns (he : Evidence u r δ T)
    (hm : Step m) (hρ' : ρ ≤ 1) (hd : δ ≤ ρ/400) (hb : 2*Path.band m ≤ ρ/400)
    (s : Bool) :
    OpenRows u (fun i => trim ρ (T.switched m i)) (choice s) (choice (!s)) (200*r.A) := by
  have hh := he.rear s m hm
  have hu := trim_upper hρ' (mul_pos (by norm_num : (0:ℝ) < 2) (Path.band_pos hm.1))
    hb r.nn (choice_facing s) hh.pos hh.unit
    (fun b hd' hh => he.auxiliary s m hm b ((mul_pos (by norm_num) (Path.band_pos hm.1)).trans_le
      (hb.trans hd')) (hd.trans hd') hh)
  exact hu.openRows r.nn (choice_facing s) (hh.pos.mono fun _ hi => trim_pos ρ hi) (trim_unit ρ hh.unit)

theorem tested_contradiction (he : Evidence u r δ T)
    (hm : Step m) (hd : δ ≤ gap j k J / 400) (hb : 2*Path.band m ≤ gap j k J / 400)
    (ht : 8*dy J*r.pairCost j k ≤ 1/8) (ha : PaidEven u T m (gap j k J))
    (hM : GainCost M) (hy : FourthTest (Q (approximant k)) H)
    (hj : charge (200*r.A) M H j ≤ 1/8) (hk : charge (200*r.A) M 1 k ≤ 1/8) :
    False := by
  obtain ⟨hρ,hρ'⟩ := gap_range j k J
  have hl : gap j k J / 400 ≤ edge j k := by linarith only [hρ,gap_le j k J]
  have ht' := retained_main he hm (hd.trans hl) (hb.trans hl) ht ha
  have hf := he.rear false m hm
  have hq := retained_bound hρ hρ' (Eventually.of_forall fun i => trim_retains _ (T.switched m i))
    (hf.pos.mono fun _ hi => trim_pos _ hi) ((he.noPair m hm).mono fun _ hi => trim_holds _ hi)
    (trim_unit _ hf.unit) (trim_unit _ (he.rear true m hm).unit)
    (retained_columns he hm hρ'.le hd hb false) (retained_columns he hm hρ'.le hd hb true)
    hM (mul_nonneg (by norm_num) r.nn) j k hy ht'
  linarith only [hq,hj,hk]

#print axioms tested_contradiction
end EHReflect.Resolution
