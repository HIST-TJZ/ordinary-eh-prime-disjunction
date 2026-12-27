import EHReflect.OppEstimate

/-! Quadratic and cubic comparison on the exchanged lists, with identical constants. -/
noncomputable section
namespace EHReflect.Arithmetic.PowerDomain
open Short Limit Finset Filter Topology MeasureTheory Moments
open scoped ContDiff

variable {ι : Type*} {u : Ultrafilter ι} {S : ι → ℕ}
    {o : Mode} {b D B C : ℝ} {X k j : ℕ} {g : Parts → ℝ}
variable (p : PowerDomain o b k D g)
include p

theorem flip_signed_limit (he : EHAt (stride (b+o.loss))) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i)) (j : ℕ) :
    Tendsto (fun i => (powerTest j (cutoff b o.loss) b g).flipObserved o (S i) k {1}) u
      (𝓝 (dual k (mainPower j (common u S b)) g)) := by
  obtain ⟨B,hB⟩ := short_cost j p.span
  obtain ⟨_,_,hm⟩ := common_limit u S hS
  have hv := ((p.core_limit_at_level he j).comp hS).mul (hm b p.pos p.le).2
  rw [integral_leading] at hv
  let J := powerTest j (cutoff b o.loss) b g
  have ht : ∀ᶠ i in (u : Filter ι), J.ShortTest o (S i) k {1} (b+o.loss) (D*B) :=
    (hS.eventually window_eventual).mono fun _ hw => p.short hB hw.log_pos
  refine Test.flipped_limit_at_level (J:=fun _ => J) (K:=fun _ => {1}) he p.mode p.slack hS hX ht ?_
  simp only [J,power_value]
  exact hv

theorem flip_margin (he : EHAt (stride (b+o.loss))) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i))
    (hC : ShieldBound C) (hf : ReverseCost j B) (hj : j = 2 ∨ j = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in (u : Filter ι),
      |o.flipMoment (board (S i)) b k j g - dual k (mainPower j (common u S b)) g| ≤
      2*envelopeRate B C * (cutoff b o.loss)^(j-1)/b * (∫ t, g t ∂simplex k 1) + ε := by
  let h := cutoff b o.loss
  let c := dual k (mainPower j (common u S b)) g
  have h₁ := (p.error_limit_at_level he B C (show 1 ≤ j by omega)).comp hS
  have h₂ := ((p.flip_signed_limit he hS hX j).sub_const c).abs
  have h₃ := ((drift_limit h).comp hS).mul_const |c|
  have ht := (h₁.add h₂).add h₃
  rw [show dual k (mainPower j (common u S b)) g - c = 0 from sub_self _,abs_zero,
    add_zero,zero_mul,add_zero] at ht
  filter_upwards [hX,hS.eventually p.room,hS.eventually window_eventual,
    hS.eventually (log_gap_zero.eventually (gt_mem_nhds p.span)),
    ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))]
    with i hi hr hw hg hl
  have hc := p.flip_clamp hj hw.log_pos hg.le
  have hd := p.flip_completion hC hf (hr hi) hg.le
  have hu := (abs_sub_le _ ((powerTest j h b g).flipObserved o (S i) k {1}) c).trans
    (add_le_add_right hd _)
  exact (hc.distance (drift_nn p.span _) c).trans ((add_le_add_right hu _).trans hl.le)


#print axioms flip_signed_limit
#print axioms flip_margin
end EHReflect.Arithmetic.PowerDomain
