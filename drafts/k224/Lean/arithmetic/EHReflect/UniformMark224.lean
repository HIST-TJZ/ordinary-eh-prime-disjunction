import EHReflect.DirectMarkRate224
noncomputable section
namespace EHReflect.Arithmetic.DirectMark224
open Short Finset Limit Filter Topology MeasureTheory
open Resolution.Aux224
open Resolution.Sharp (aux_guard224)

theorem norm_uniform {B eps : ℝ} (hB : 0≤B) (heps : 0<eps) :
    ∀ᶠ X : ℕ in atTop,∀ H, SmoothCost 7 B H → Ends H →
      0≤Test.norm X (Lane.squared H) ∧ Test.norm X (Lane.squared H)≤energy497 H+eps := by
  filter_upwards [window_eventual,paired_eventual497 one_pos le_rfl hB heps] with X hw hX
  intro H hc he
  have hnormal : Test.norm X (Lane.squared H)=paired X 1 H := by
    simpa only [Test.norm,div_one] using Lane.squared_scaled X 1 H
  rw [hnormal]
  have hh := hX _ he hc.shorten
  exact ⟨mul_nonneg (factor_pos hw).le (Short.square_nn (prime_large _ _) _ _),
    by simpa only [one_mul] using hh⟩

theorem quotient_uniform {B eps : ℝ} (hB : 0≤B) (heps : 0<eps) :
    ∀ᶠ X : ℕ in atTop,∀ H, SmoothCost 7 B H → Ends H → ∀ z>0,
      0≤Test.norm X (Lane.squared (quotientStep H z)) ∧
      Test.norm X (Lane.squared (quotientStep H z))≤cumulative (deriv (deriv H)) 1+eps := by
  filter_upwards [window_eventual,paired_eventual497 one_pos le_rfl hB heps] with X hw hX
  intro H hc he z hz
  have he' : Ends (quotientStep H z) := by
    intro x hx
    rw [quotientStep,stepDiff,he _ hx,he _ (hx.trans (le_add_of_nonneg_right hz.le)),sub_self,zero_div]
  have hn := hX _ he' (hc.quotient hz)
  have hq := quotient_energy hc he hz
  have hnormal : Test.norm X (Lane.squared (quotientStep H z))=paired X 1 (quotientStep H z) := by
    simpa only [Test.norm,div_one] using Lane.squared_scaled X 1 (quotientStep H z)
  rw [hnormal]
  exact ⟨mul_nonneg (factor_pos hw).le (Short.square_nn (prime_large _ _) _ _),
    by linarith only [hn,hq]⟩

theorem ready_uniform {L : ℕ} (he : EHAt L) {B r w l0 l1 E1 E2 eps : ℝ}
    (hB : 0≤B) (hr : 0<r) (hw : 0<w) (hw1 : w≤r) (hw2 : w≤1) (hl0 : 0<l0) (hl1 : 0<l1)
    (heps : 0<eps) :
    ∀ᶠ X : ℕ in atTop,∀ H, SmoothCost 7 B H → Ends H → (∀ x,r<x → H x=0) →
      energy497 H≤E1 → cumulative (deriv (deriv H)) 1≤E2 →
      (singletonBatch (1/(2*l0)) H).Ready X (1/(2*l0)*B^2) (w+2*r) ((E1+eps)/(2*l0)) ∧
      (singletonBatch (l0/2) (rescale w aux)).Ready X (l0/2) (w+2*r) (l0/2*((101/100)/w)) ∧
      (markedQ X w l1 H).Ready X (Real.sqrt w/(2*l1)*B^2) (w+2*r)
        ((E2+eps)/(2*l1)*(2*Real.sqrt w+eps)) ∧
      (markedR X w l1).Ready X (w*l1*Real.sqrt w/2) (w+2*r) ((101/100)*l1/2*(2*Real.sqrt w+eps)) := by
  filter_upwards [window_eventual,norm_uniform hB heps,quotient_uniform hB heps,
    aux_guard224,sized_eventual hw hw2,(sqrtMass_limit he hw hw2).eventually (gt_mem_nhds (show 2*Real.sqrt w<2*Real.sqrt w+eps by linarith))]
    with X hX hN hQ hG hS hM
  intro H hc hends hs hE1 hE2
  have hN := hN _ hc hends
  have hQ := hQ _ hc hends
  have h0 := singleton_ready (X:=X) (c:=1/(2*l0)) (show 0≤1/(2*l0) by positivity)
    (profile_ctrl hc hs) hN.1 (hN.2.trans (add_le_add_right hE1 _))
  have h1 := singleton_ready (X:=X) (c:=l0/2) (show 0≤l0/2 by positivity)
    (aux_ctrl hw) (hG w hS).1 (hG w hS).2
  have h2 := markedQ_ready hw hl1 hX.log_pos (sq_nonneg B)
    (fun z hz=>quotient_ctrl hc hz hs)
    (fun p hp=>let h := hQ _ (coord_range hX.log_pos (upto_mem.mp hp).1).1; ⟨h.1,h.2.trans (add_le_add_right hE2 _)⟩)
  have h3 := markedR_ready hw hl1 hX.log_pos
    (fun p hp=>hG _ (coord_sized hX (upto_mem.mp hp).1))
  have hE : 0≤E2+eps := by
    have hh := intervalIntegral.integral_nonneg_of_forall (μ:=volume) zero_le_one (fun x=>sq_nonneg (deriv (deriv H) x))
    change 0≤cumulative (deriv (deriv H)) 1 at hh
    linarith
  exact ⟨h0.widen (by linarith) (by ring_nf; rfl),
    (by simpa only [mul_one] using h1.widen (w':=w+2*r) (by linarith) le_rfl),
    h2.widen le_rfl (mul_le_mul_of_nonneg_left hM.le (by positivity)),
    h3.widen (by linarith) (mul_le_mul_of_nonneg_left hM.le (by positivity))⟩

#print axioms ready_uniform
end EHReflect.Arithmetic.DirectMark224
