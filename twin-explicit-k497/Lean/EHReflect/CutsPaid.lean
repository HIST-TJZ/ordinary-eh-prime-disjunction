import EHReflect.CutsCost
import EHReflect.CutsProbe
import EHReflect.FifthConclusion

/-! The fourth-moment and geometric estimates need only a lower bound on the chosen roughness. -/
noncomputable section
namespace EHReflect.Resolution.Adjacent
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open scoped ContDiff

open Geo Path Moments Opposite Speed
variable {L r d a j k J : ℕ} {β : Type*} {u : Ultrafilter ℕ} {T : Tables β}

theorem lowPaid (h : Good L r a d) (hρ : Down 2 (gap j k J) (-L))
    (he : Evidence u numericRates (rad (Speed.position (2^d))) T)
    (ho : Other u T numericRates (Opposite.sieve (2^d))) :
    OnlyLow u T (bulk (2^d)) (gap j k J) (scale r) r := by
  intro s n hn heven
  let z := (2:ℕ)^d
  have hx := budget h.box
  have hm := hx.m_ge
  have hd := Speed.firstWidth h.box
  have hd' := (Speed.lastWidth z).le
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
  have hw : width (Speed.fineIndex z) ≤ Opposite.threshold z := by
    rw [← Speed.lastWidth z]
    exact (Speed.sieveAbove h.box).trans (hx.b_le.trans (div_le_self hx.τ_pos.le (by norm_num)))
  have hi := Speed.payPlain he ho hm (Speed.fineGe h.box) hd hd' hx.τ_pos hx.τ_le hw
    hx.b_pos hx.b_le (Speed.downHeight h.box).pos hx.t_pos hx.t_le hg
  have hj := (switchWindow_bounds (band_pos hm) (band_limit hm)).1
  have hu := (div_le_iff₀ hj).mpr (hi.trans h.transfer)
  exact (add_le_add h.moment hu).trans_eq (by rw [← add_div,load8,pow_succ (2:ℝ) (Speed.grade L a),mul_two])

#print axioms lowPaid

end EHReflect.Resolution.Adjacent
