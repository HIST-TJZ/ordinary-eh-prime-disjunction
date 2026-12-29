import EHReflect.SupportBudget

/-! Pay the original low even ranks on genuine rows with the sharper fine scale. -/
noncomputable section
namespace EHReflect.Resolution.Support
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Geo Path Moments Opposite Adjacent Tower Tilt

variable {L r d a j k J : ℕ} {β : Type*} {u : Ultrafilter ℕ} {T : Tables β}

theorem below_threshold {z : ℕ} {ρ : ℝ} (h : Box z ρ) : width (Support.fineIndex z) ≤ Support.threshold z := by
  rw [← Support.lastWidth z]
  exact (upPosition h).le (h.downRad 380) (by decide)

theorem above_threshold {z : ℕ} {ρ : ℝ} (h : Box z ρ) :
    Support.threshold z ≤ width (bulk z) :=
  (h.upRad 380).le h.downWidth (by decide)

theorem lowPaid (h : Good L r a d) (hρ : Down 2 (gap j k J) (-L))
    (he : Evidence u numericRates (rad (Support.position (2^d))) T)
    (ho : Other u T numericRates (Support.cutoff (2^d))) :
    OnlyLow u T (bulk (2^d)) (gap j k J) (scale r) r := by
  intro s n hn heven
  let z := (2:ℕ)^d
  have hm := h.box.bulkGe
  have hd := Support.firstWidth h.box
  have hd' := (Support.lastWidth z).le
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
  refine Speed.patchBound (U:=load8 L a d) (choice_facing s) hs (width_pos hm) h₀ (orderOdd (L+a+2))
    (orderLarge (L+a+2)) (Speed.lengthCovers hρ h.bits) hn hp.pos ht ?_ (by unfold load8;positivity)
    h.fee
  apply cutsProbe hg hc hn heven hm (Nat.le_trans (by decide : 1 ≤ 2) (orderLarge (L+a+2)))
  have hw := below_threshold h.box
  have ht' := above_threshold h.box
  have hi := Support.transfer he ho hm (Support.fineGe h.box) hd'
    (h.box.downRad 380).pos (Support.thresholdSmall h.box) hw ht'
    (Support.downSieve h.box).pos (Support.cutoffSmall h.box) (Support.downHeight h.box).pos
    (h.box.downRad 250).pos (thread_lt h.box) (cutoff_small h.box) hg
  have hj := (switchWindow_bounds (band_pos hm) (band_limit hm)).1
  have hu := (div_le_iff₀ hj).mpr (hi.trans (Support.pay h))
  exact (add_le_add h.moment hu).trans_eq
    (by rw [← add_div,load8,pow_succ (2:ℝ) (Speed.grade L a),mul_two])

#print axioms lowPaid

end EHReflect.Resolution.Support
