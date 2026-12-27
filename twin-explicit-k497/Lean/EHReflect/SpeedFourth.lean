import EHReflect.SpeedSum

/-! A uniform majorant for the opposing sieve square squared, using the previously proved continuous fourth moment. -/
noncomputable section
namespace EHReflect.Resolution.Speed
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

variable {β : Type*} {u : Ultrafilter ℕ} {T : Tables β} {r : Rates}
    {δ f b τ : ℝ} {s : Bool}

def slope (f : ℝ) := transitionPrice 5 * (1/f)^5
def envelope (A f b : ℝ) := A/b * fourthPeak (slope f) + 1
def upper (f τ b : ℝ) := gain τ b last first (testFour (sieveProfile f))

theorem sieveCost (hf : 0 < f) (hf' : f ≤ 1) : SmoothCost 5 (slope f) (sieveProfile f) := by
  have hg : 1 ≤ 1/f := (one_le_div hf).mpr hf'
  have hj := (transition 5).affine_global hg
    (by simp only [abs_neg,abs_of_pos (by positivity : 0 < 1/f),le_refl] : |-(1/f)| ≤ 1/f)
    1 (Icc 0 1)
  have hh : Jet (Icc 0 1) 5 (slope f) (sieveProfile f) := by
    rw [show sieveProfile f = (fun x => Real.smoothTransition (-(1/f)*x + 1)) by
      funext x;unfold sieveProfile baseSieve;congr 1;ring]
    exact hj
  exact hh.smooth (fun _ hx => profile_vanish hf (hf'.trans hx.le))

theorem upper_nn (f τ b : ℝ) (w : Pair) : 0 ≤ upper f τ b w :=
  gain_nn _ _ _ _ (testFour_nn _) w

theorem fourthUpper (he : Evidence u r δ T) (ho : Other u T r b)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hb : 0 < b) (hu : b ≤ τ/200)
    (hf : 0 < f) (hf' : f ≤ 1) (s : Bool) :
    ∀ᶠ i in (u : Filter ℕ), (T.forward s i).eval (upper f τ b) ≤ envelope r.A f b := by
  have hc : Continuous (testFour (sieveProfile f)) :=
    (Q_cont (profile_smooth f).continuous).pow 4
  exact control (ho s) (he.other s) (he.front s).pos reverseFacing r.nn hb
    (by linarith only [hτ',hu]) (by linarith only [hb]) hτ hτ' (by linarith only [hu])
    hc (testFour_nn _) (fourthSum (sieveCost hf hf') hτ hτ' _)

#print axioms sieveCost
#print axioms fourthUpper

end EHReflect.Resolution.Speed
