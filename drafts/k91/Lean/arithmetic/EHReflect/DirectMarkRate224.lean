import EHReflect.QuotientNorm224
import EHReflect.FloorWidth
noncomputable section
namespace EHReflect.Arithmetic.DirectMark224
open Short Finset Limit Filter Topology MeasureTheory
open Resolution.Aux224
open Resolution.Sharp (aux_guard224)

theorem norm_fixed {H : ℝ→ℝ} {B E eps : ℝ}
    (hc : SmoothCost 7 B H) (he : Ends H) (hE : energy497 H≤E) (heps : 0<eps) :
    ∀ᶠ X : ℕ in atTop,0≤Test.norm X (Lane.squared H) ∧ Test.norm X (Lane.squared H)≤E+eps := by
  filter_upwards [window_eventual,paired_eventual497 one_pos le_rfl hc.nn heps] with X hw hX
  have hnormal : Test.norm X (Lane.squared H)=paired X 1 H := by
    simpa only [Test.norm,div_one] using Lane.squared_scaled X 1 H
  rw [hnormal]
  have hh := hX _ he hc.shorten
  exact ⟨mul_nonneg (factor_pos hw).le (Short.square_nn (prime_large _ _) _ _),
    by linarith only [hh,hE]⟩

theorem coord_sized {X p : ℕ} (hw : Window X (pre X)) (hp : p∈primes X) : Sized X (coord X p) := by
  have he := large_mem.mp hp
  have hh : floorWidth X≤coord X p := by
    apply div_le_div_of_nonneg_right _ hw.log_pos.le
    exact Real.log_le_log (by exact_mod_cast pre_pos X) (by exact_mod_cast he.2.2.le)
  exact (floor_size hw).up hh (coord_range hw.log_pos hp).2

theorem profile_ctrl {H : ℝ→ℝ} {B r : ℝ} (hc : SmoothCost 7 B H)
    (hs : ∀ x,r<x → H x=0) :
    (Lane.squared H).Controls (B^2) (2*r) :=
  Lane.square_ctrl hc.bound hs

theorem quotient_ctrl {H : ℝ→ℝ} {B r z : ℝ} (hc : SmoothCost 7 B H) (hz : 0<z)
    (hs : ∀ x,r<x → H x=0) :
    (Lane.squared (quotientStep H z)).Controls (B^2) (2*r) := by
  apply Lane.square_ctrl (hc.quotient hz).bound
  intro x hx
  rw [quotientStep,stepDiff,hs _ hx,hs _ (hx.trans_le (le_add_of_nonneg_right hz.le)),sub_self,zero_div]

def rate (w l0 l1 E1 E2 : ℝ) :=
  E1/(2*l0)+l0/2*((101/100)/w)+(E2/(2*l1)+(101/100)*l1/2)*(2*Real.sqrt w)

theorem ready_eventual {L : ℕ} (he : EHAt L) {H : ℝ→ℝ} {B r w l0 l1 E1 E2 eps : ℝ}
    (hc : SmoothCost 7 B H) (hends : Ends H) (hs : ∀ x,r<x → H x=0)
    (hE1 : energy497 H≤E1) (hE2 : cumulative (deriv (deriv H)) 1≤E2)
    (hr : 0<r) (hw : 0<w) (hw1 : w≤r) (hw2 : w≤1) (hl0 : 0<l0) (hl1 : 0<l1)
    (heps : 0<eps) :
    ∀ᶠ X : ℕ in atTop,
      (singletonBatch (1/(2*l0)) H).Ready X (1/(2*l0)*B^2) (w+2*r) ((E1+eps)/(2*l0)) ∧
      (singletonBatch (l0/2) (rescale w aux)).Ready X (l0/2) (w+2*r) (l0/2*((101/100)/w)) ∧
      (markedQ X w l1 H).Ready X (Real.sqrt w/(2*l1)*B^2) (w+2*r)
        ((E2+eps)/(2*l1)*(2*Real.sqrt w+eps)) ∧
      (markedR X w l1).Ready X (w*l1*Real.sqrt w/2) (w+2*r) ((101/100)*l1/2*(2*Real.sqrt w+eps)) := by
  filter_upwards [window_eventual,norm_fixed hc hends hE1 heps,quotient_eventual hc hends hE2 heps,
    aux_guard224,sized_eventual hw hw2,(sqrtMass_limit he hw hw2).eventually (gt_mem_nhds (show 2*Real.sqrt w<2*Real.sqrt w+eps by linarith))]
    with X hX hN hQ hG hS hM
  have h0 := singleton_ready (X:=X) (c:=1/(2*l0)) (show 0≤1/(2*l0) by positivity)
    (profile_ctrl hc hs) hN.1 hN.2
  have h1 := singleton_ready (X:=X) (c:=l0/2) (show 0≤l0/2 by positivity)
    (aux_ctrl hw) (hG w hS).1 (hG w hS).2
  have h2 := markedQ_ready hw hl1 hX.log_pos (sq_nonneg B)
    (fun z hz=>quotient_ctrl hc hz hs)
    (fun p hp=>hQ _ (coord_range hX.log_pos (upto_mem.mp hp).1).1)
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

#print axioms ready_eventual
end EHReflect.Arithmetic.DirectMark224
