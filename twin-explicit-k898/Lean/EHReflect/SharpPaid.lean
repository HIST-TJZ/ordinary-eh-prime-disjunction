import EHReflect.SharpCost

/-! Pay the original low even ranks on genuine rows with the sharper fine scale. -/
noncomputable section
namespace EHReflect.Resolution.Sharp
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Geo Path Moments Opposite Tower Tilt
open Balance (load14 fineIndex thread threshold cutoff height full below_threshold above_threshold thread_lt cutoff_small)

variable {L r d a j k J : ℕ} {β : Type*} {u : Ultrafilter ℕ} {T : Tables β}

theorem pay (h : Good L r a d) :
    let z := (2:ℕ)^d
    Balance.total numericRates (bulk z) (Balance.fineIndex z) (Balance.thread z) (Balance.threshold z)
      (Balance.cutoff z) (Balance.height z) ≤ ((2:ℝ)^(6130:ℕ)/(z:ℝ)^14) * switchWindow (Path.band (bulk z)) := by
  intro z
  have hp : 1 ≤ (2:ℝ)^(6130:ℕ) := one_le_pow₀ (by norm_num)
  have hv := (downOne h.box.base).div ((upBase h.box.base).pow 14) (by
    have := basePos h.box.base;positivity)
  have hh := (full h.box h.small h.peak).le (hv.mul h.box.downWindow) (by decide)
  exact hh.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp
    (by positivity)) h.box.downWindow.pos.le)

theorem lowPaid (h : Good L r a d) (hρ : Down 2 (gap j k J) (-L))
    (he : Evidence u numericRates (rad (Balance.position (2^d))) T)
    (ho : Other u T numericRates (Balance.cutoff (2^d))) :
    OnlyLow u T (bulk (2^d)) (gap j k J) (scale r) r := by
  intro s n hn heven
  let z := (2:ℕ)^d
  have hm := h.box.bulkGe
  have hd := Balance.firstWidth h.box
  have hd' := (Balance.lastWidth z).le
  obtain ⟨g,hg⟩ := front_exists he s hm hd
  obtain ⟨c,hc⟩ := rear_exists he hm hd hg
  have hp := he.rear s _ (at_step hm)

  have hs := (gap_range j k J).2
  have hb := h.rough hρ
  have h₀ : width (bulk z) ≤ gap j k J/2 := by
    linarith only [width_band hm,hb,hρ.pos]
  have h₁ : Four.rankFactor n ≤ (r:ℝ) := by rw [Four.rankFactor];exact_mod_cast (show n+1 ≤ r from hn)
  have h₂ := (mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 50) (change_pos hm).le)).trans h.rank
  have ht := hc.family.exact hp.unit (change_pos hm) h₂ _ (probeCont (Speed.length L a))
  refine Speed.patchBound (U:=load14 d) (choice_facing s) hs (width_pos hm) h₀ (orderOdd (L+a+2))
    (orderLarge (L+a+2)) (Speed.lengthCovers hρ h.bits) hn hp.pos ht ?_ (by unfold load14;positivity)
    h.fee
  apply balancedProbe hg hc hn heven h.bulkDepth hm (Nat.le_trans (by decide : 1 ≤ 2) (orderLarge (L+a+2)))
  have hw := below_threshold h.box
  have ht' := above_threshold h.box
  have hi := Balance.transfer he ho hm (Balance.fineGe h.box) h.fineDepth hd'
    (h.box.downRad 390).pos (Balance.thresholdSmall h.box) hw ht'
    (Balance.downSieve h.box).pos (Balance.cutoffSmall h.box) (Balance.downHeight h.box).pos
    (h.box.downRad 258).pos (thread_lt h.box) (cutoff_small h.box) hg
  have hj := (switchWindow_bounds (band_pos hm) (band_limit hm)).1
  have hu := (div_le_iff₀ hj).mpr (hi.trans (Sharp.pay h))
  exact (add_le_add h.moment hu).trans_eq
    (by rw [← add_div,load14,pow_succ (2:ℝ) 6130,mul_two])

#print axioms pay
#print axioms lowPaid

end EHReflect.Resolution.Sharp
