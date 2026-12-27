import EHReflect.K497ThirdAt
import EHReflect.K497TiltFinish
import EHReflect.K497RateWidth
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 3000
namespace EHReflect.Resolution.K497Integration
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
variable {v : Ultrafilter ℕ} {S : ℕ→ℕ}
theorem thirdClosed (he : EHAt (level fineIndex)) (hS : Tendsto S v atTop)
    (hX : ∀ᶠ i in (v : Filter ℕ),GoodBase (S i)) (s : Bool) :
    ∀ᶠ i in (v:Filter ℕ),((board (S i)).front s).eval
      ((tiny τ).indicator (Opposite.wide b))≤6*(τ/b)^2*(2^27/b) := by
  have hh := Quadratic.wide_chargeAt (supported n_ge he (show f≤1/64 by rw [fine_eq];norm_num)) hS hX s
    b_pos (by norm_num [b] : b≤1) (by norm_num [b] : b<1/12) τ_pos (by norm_num [τ])
  exact hh.mono fun i hi => hi.trans (mul_le_mul_of_nonneg_left
    (Quadratic.thirdCap_boundAt b_pos (by norm_num [b])) (by positivity))

theorem frontFixed (cert : Rate.EnergyCertificate) (he : EHAt (level fineIndex)) (hS : Tendsto S v atTop)
    (hX : ∀ᶠ i in (v : Filter ℕ),GoodBase (S i)) (s : Bool) {x : ℝ}
    (hx : 0<x) (hx' : x<1/12) (hf : f≤x) :
    Fixed v (fun i => (board (S i)).front s) first last x 0 (common v S x) A := by
  exact Rate.width_terms cert n_ge he hS hX (.direct s) trivial hx (by simpa [Mode.loss] using hx') hf

theorem rearFixed (cert : Rate.EnergyCertificate) (he : EHAt (level fineIndex)) (hS : Tendsto S v atTop)
    (hX : ∀ᶠ i in (v : Filter ℕ),GoodBase (S i)) (s : Bool) :
    Fixed v (fun i => (board (S i)).switched d) (choice s) (choice (!s)) b (2*d) (common v S b) A :=
  Rate.width_terms cert n_ge he hS hX (.reverse s d) ⟨d_pos,by norm_num [d]⟩ b_pos coarse_room
    (show f≤b by rw [fine_eq];norm_num [b])

theorem actualMoments (cert : Rate.EnergyCertificate) (he : EHAt (level fineIndex))
    (hS : Tendsto S v atTop) (bad : ∀ i, Bad (S i)) (s : Bool) :
    ∃ c, Family v (samples (fun i=>(board (S i)).switched d) (choice s) (choice (!s))
      b (b+2*d)) (A/b) c ∧ K497.evenCap c := by
  have hX : ∀ᶠ i in (v:Filter ℕ),GoodBase (S i) := Eventually.of_forall fun i=>(bad i).1
  have hfront := frontFixed cert he hS hX s b_pos (by norm_num [b]) (show f≤b by rw [fine_eq];norm_num [b])
  have hfine := frontFixed cert he hS hX s fine_pos fine_room le_rfl
  have hr := rearFixed cert he hS hX s
  obtain ⟨a,ha⟩ := frontAt hS bad s b_pos hfront
  obtain ⟨c,hc⟩ := frontAt hS bad s fine_pos hfine
  obtain ⟨g,hg⟩ := rearAt hS s b_pos d_pos (by norm_num [d]) (by norm_num [b,d,Four.rankFactor])
    (by norm_num [b,Four.rankFactor]) hr
  have hfee := forwardAt hS ha hc (exactFineAt hS hc hfine) (thirdClosed he hS hX s) (fourthClosed he hS hX s)
  refine ⟨g,hg.family,?_⟩
  intro w hw hpos ho hl hgrade
  exact exactRearAt hS ha hg hr hfee hw hpos ho
    ⟨le_rfl,Nat.cast_nonneg _,by exact_mod_cast hgrade⟩ hl
#print axioms thirdClosed
#print axioms actualMoments
end EHReflect.Resolution.K497Integration
