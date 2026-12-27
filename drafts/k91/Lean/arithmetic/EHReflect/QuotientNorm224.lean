import EHReflect.QuotientEnergy224
noncomputable section
namespace EHReflect.Arithmetic.DirectMark224
open Short Finset Limit Filter Topology MeasureTheory Set
open scoped Interval
open intervalIntegral

theorem deriv_quotient {H : ℝ→ℝ} {B z : ℝ} (hc : SmoothCost 7 B H) (hz : 0<z) (x : ℝ) :
    deriv (quotientStep H z) x = -(∫ t in x..x+z,deriv (deriv H) t)/z := by
  have hd := ((stepDiff_deriv hc.d z x).div_const z).deriv
  change deriv (quotientStep H z) x = quotientStep (deriv H) z x at hd
  rw [hd,quotientStep,stepDiff]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hc.down.d x)
    (hc.down.down.cont.intervalIntegrable (μ:=volume) x (x+z))
  rw [he]
  ring

theorem quotient_energy {H : ℝ→ℝ} {B z : ℝ} (hc : SmoothCost 7 B H) (he : Ends H) (hz : 0<z) :
    energy497 (quotientStep H z)≤cumulative (deriv (deriv H)) 1 := by
  unfold energy497
  simp_rw [deriv_quotient hc hz,neg_div,neg_sq]
  exact averaged_energy hc.down.down.cont (he.down hc |>.down hc.down) hz

theorem quotient_eventual {H : ℝ→ℝ} {B E eps : ℝ}
    (hc : SmoothCost 7 B H) (he : Ends H) (hE : cumulative (deriv (deriv H)) 1≤E) (heps : 0<eps) :
    ∀ᶠ X : ℕ in atTop,∀ z>0,
      0≤Test.norm X (Lane.squared (quotientStep H z)) ∧
      Test.norm X (Lane.squared (quotientStep H z))≤E+eps := by
  filter_upwards [window_eventual,paired_eventual497 one_pos le_rfl hc.nn heps] with X hw hX
  intro z hz
  have he' : Ends (quotientStep H z) := by
    intro x hx
    rw [quotientStep,stepDiff,he _ hx,he _ (hx.trans (le_add_of_nonneg_right hz.le)),sub_self,zero_div]
  have hn := hX _ he' (hc.quotient hz)
  have hq := quotient_energy hc he hz
  have hnormal : Test.norm X (Lane.squared (quotientStep H z))=paired X 1 (quotientStep H z) := by
    simpa only [Test.norm,div_one] using Lane.squared_scaled X 1 (quotientStep H z)
  rw [hnormal]
  exact ⟨mul_nonneg (factor_pos hw).le (Short.square_nn (prime_large _ _) _ _),
    by linarith only [hn,hq,hE]⟩

#print axioms quotient_energy
#print axioms quotient_eventual
end EHReflect.Arithmetic.DirectMark224
