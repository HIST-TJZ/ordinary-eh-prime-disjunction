import EHReflect.LeibnizRates

/-! The support-aware fourth moment applies to the actual forward rows, at exactly the original coarse sieve width. -/
noncomputable section
namespace EHReflect.Resolution.Leibniz
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Speed Opposite Support

variable {β : Type*} {u : Ultrafilter ℕ} {T : Tables β} {r : Rates}
    {δ f b τ : ℝ} {s : Bool}

def major (A f b : ℝ) := A/b * (fourthPeak (quotCap 5)*(1/f)) + 1

theorem fourthSum (hf : 0 < f) (hf' : f ≤ 1) (hτ : 0 < τ) (ht : τ ≤ f) (d : ℕ) :
    (∑ n ∈ range d, natInt n (τ/2) 1 (testFour (sieveProfile f))) ≤
       fourthPeak (quotCap 5)*(1/f) := by
  have h := (fifth hf hf' (quotCap 5)).2 ((τ/2)/f) (by positivity)
    ((div_le_one hf).mpr (by linarith only [hτ,ht])) 1 (by norm_num) le_rfl
      baseSieve (Leibniz.base 5 (by decide)) base_ends d
  simpa only [Support.cost,rankTotal,mul_div_cancel₀ _ hf.ne',one_mul] using h

theorem fourthUpper (he : Evidence u r δ T) (ho : Other u T r b)
    (hτ : 0 < τ) (ht : τ ≤ f) (hb : 0 < b) (hu : b ≤ τ/200)
    (hf : 0 < f) (hf' : f ≤ 1) (s : Bool) :
    ∀ᶠ i in (u : Filter ℕ), (T.forward s i).eval (Speed.upper f τ b) ≤ major r.A f b := by
  have hc : Continuous (testFour (sieveProfile f)) :=
    (Q_cont (Limit.profile_smooth f).continuous).pow 4
  exact Speed.control (ho s) (he.other s) (he.front s).pos reverseFacing r.nn hb
    (by linarith only [ht,hf',hu]) (by linarith only [hb]) hτ (ht.trans hf')
    (by linarith only [hu]) hc (testFour_nn _) (fourthSum hf hf' hτ ht _)

#print axioms fourthSum
#print axioms fourthUpper

end EHReflect.Resolution.Leibniz
