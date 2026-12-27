import EHReflect.WeightRemainder

/-! Each ordinary projection costs at most one sixteenth and so does its restricted even square. -/
noncomputable section
namespace EHReflect.Resolution.Weighted
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Four Mirror

variable {m p t u w G q L r a l j k J : ℕ} {β : Type*} {v : Ultrafilter ℕ}
    {T : Tables β} {F : ℝ → ℝ} {ρ : ℝ}

theorem Parameters.payFee (h : Parameters m p t u w G q L r a l)
    (he : Evidence v numericRates (rad (posIndex p)) T)
    (ho : Opposite.Other v T numericRates (sieve u))
    (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1) (s : Bool) (hF : Regular F)
    (ht : UpperRanks v (T.switched (2^m)) (choice s) (choice (!s))
      (ρ/400) (2*band (2^m)) Sharp.allowance) :
    ∀ᶠ i in (v : Filter ℕ),
      (T.switched (2^m) i).eval (Weighted.fee ρ r L (choice s) (choice (!s)) F) ≤ 1/8 := by
  have hm := pairGe h.budget.bulk
  have hh := he.rear s _ (at_step hm)
  have hp := h.squarePaid he ho hρ hρ' s hF
  have hy := hF.control hρ hρ' ht hh.unit hh.pos (choice_facing s)
    (mul_pos (by norm_num) (band_pos hm)) (roughBand hρ h.rough)
  filter_upwards [hp,hy] with i h₁ h₂
  rw [Weighted.fee,Row.add,Row.smul,Row.smul]
  exact (add_le_add h₁ h₂).trans (by norm_num)

theorem Parameters.retain (h : Parameters m p t u w G q L r a l)
    (he : Evidence v numericRates (rad (posIndex p)) T)
    (ho : Opposite.Other v T numericRates (sieve u))
    (hρ : Down 2 (gap j k J) (-L))
    (htop : ∀ s, UpperRanks v (T.switched (2^m)) (choice s) (choice (!s))
      (gap j k J/400) (2*band (2^m)) Sharp.allowance)
    (hz : Tendsto (fun i => (T.switched (2^m) i).eval (blend j k)) v (𝓝 1))
    (hsym : ∀ᶠ i in (v : Filter ℕ), (T.switched (2^m) i).eval (Mirror.small j k J) ≤ 3/16) :
    ∀ᶠ i in (v : Filter ℕ),
      5/16 ≤ (trim (gap j k J) (T.switched (2^m) i)).eval (blend j k) := by
  have hm := pairGe h.budget.bulk
  have hb := roughBand hρ h.rough
  have hx := Sharp.highNumeric hρ h.high
  have hp := (he.rear false _ (at_step hm)).pos
  have hρ' := (gap_range j k J).2.le
  have h₁ := h.payFee he ho hρ hρ' false (leftRegular j) (htop false)
  have h₂ := h.payFee he ho hρ hρ' true (rightRegular k) (htop true)
  have h₃ := Sharp.high_estimate he false hm hρ.pos hρ' (htop false) hb r
  have h₄ := Sharp.high_estimate he true hm hρ.pos hρ' (htop true) hb r
  filter_upwards [hp,h₁,h₂,h₃,h₄,hsym,hz.eventually (lt_mem_nhds (by norm_num : (7:ℝ)/8 < 1))]
      with i hi h₁i h₂i h₃i h₄i hsymi hmi
  have hε := (Weighted.remainder r L hi j k J).trans
    (add_le_add (add_le_add hsymi (add_le_add h₁i h₂i)) (add_le_add (h₃i.trans hx) (h₄i.trans hx)))
  change 7/8 < (T.switched (2^m) i).eval (blend j k) at hmi
  linarith only [hε,hmi]

#print axioms Parameters.payFee
#print axioms Parameters.retain
end EHReflect.Resolution.Weighted
