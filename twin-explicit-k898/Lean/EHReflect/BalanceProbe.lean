import EHReflect.BalanceSwitch

/-! The polynomial lift uses only words with exclusively positive exponents, at bounded grade. -/
noncomputable section
namespace EHReflect.Resolution.Geo
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

variable {n M N : ℕ} {c : Parts → ℝ} {B : ℝ}

theorem balancedProbe {r m : ℕ} {a : Parts → ℝ} {s : Bool} {R : Rates} {β : Type*}
    {T : Tables β} {u : Ultrafilter ℕ} {b : ℝ}
    (ha : FrontData u T R s m a) (hc : RearData u T R s m a c)
    (hn : n < r) (he : Even (n+1)) (hD : Depth m) (hm : 2 ≤ m) (hM : 1 ≤ M)
    (h : 16*((4*M*r:ℕ):ℝ)^4*Completion.budget R.A*charge*rad m^36 +
      2500*Completion.budget R.A*charge*rad m^7 +
      (∫ t, a t ∂simplex 2 1)/switchWindow (band m) ≤ b) :
    (∫ t, c t*probe M t ∂simplex n 1) ≤ b*(∫ t, probe M t ∂simplex n 1) := by
  apply probeComparison hc.done.basic _ (gradeSuffices hn hM)
  intro w hl hp hg
  have hw := balanced_bound hD hm R.nn ha.done hc.link hc.done (w:=w)
    (by omega) hp (by rw [hl];exact he)
  refine hw.trans (le_trans ?_ h)
  have hp' := budget_nn R.nn
  have hq := rad_pos hm
  have hq' := charge_pos
  gcongr

#print axioms balancedProbe

end EHReflect.Resolution.Geo
