import EHReflect.SupportGrowth

/-! The support-aware fourth moment applies to the actual forward rows, at exactly the original coarse sieve width. -/
noncomputable section
namespace EHReflect.Resolution.Support
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Speed Opposite

variable {β : Type*} {u : Ultrafilter ℕ} {T : Tables β} {r : Rates}
    {δ f b τ : ℝ} {s : Bool}

def bound (A f b : ℝ) := A/b * (fourthPeak (transitionPrice 5)*(1/f)) + 1

theorem fourth_sum (hf : 0 < f) (hf' : f ≤ 1) (hτ : 0 < τ) (ht : τ ≤ f) (d : ℕ) :
    (∑ n ∈ range d, natInt n (τ/2) 1 (testFour (sieveProfile f))) ≤
       fourthPeak (transitionPrice 5)*(1/f) := by
  have h := (fifth hf hf' (transitionPrice 5)).2 ((τ/2)/f) (by positivity)
    ((div_le_one hf).mpr (by linarith only [hτ,ht])) 1 (by norm_num) le_rfl
      baseSieve (base_numeric 5) base_ends d
  simpa only [cost,rankTotal,mul_div_cancel₀ _ hf.ne',one_mul] using h

theorem fourth_upper (he : Evidence u r δ T) (ho : Other u T r b)
    (hτ : 0 < τ) (ht : τ ≤ f) (hb : 0 < b) (hu : b ≤ τ/200)
    (hf : 0 < f) (hf' : f ≤ 1) (s : Bool) :
    ∀ᶠ i in (u : Filter ℕ), (T.forward s i).eval (Speed.upper f τ b) ≤ bound r.A f b := by
  have hc : Continuous (testFour (sieveProfile f)) :=
    (Q_cont (Limit.profile_smooth f).continuous).pow 4
  exact Speed.control (ho s) (he.other s) (he.front s).pos reverseFacing r.nn hb
    (by linarith only [ht,hf',hu]) (by linarith only [hb]) hτ (ht.trans hf')
    (by linarith only [hu]) hc (testFour_nn _) (fourth_sum hf hf' hτ ht _)

#print axioms fourth_sum
#print axioms fourth_upper

end EHReflect.Resolution.Support
