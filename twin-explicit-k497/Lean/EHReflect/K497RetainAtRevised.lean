import EHReflect.K497ActualMomentsSplit
import EHReflect.K497RetainAt
import EHReflect.K497RevisedRetain
import EHReflect.K497HighTail
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 3000
namespace EHReflect.Resolution.K497Integration
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open K497
open Radius
variable {v : Ultrafilter ℕ} {S : ℕ→ℕ}

structure LowCertificateRevised : Prop where
  broadCert : ProfileCert broad 10 (390/100) (123/1000) (Four.dy 88)
  reflectCert : ProfileCert reflect 11 (1390/100) (251/1000) ((3/4)*Four.dy 50)
  broadRef : rankedRef 168 (K497.gap/2) 1 broad≤17/10
  reflectRef : rankedRef 168 (K497.gap/2) 1 reflect≤7/4

theorem lowAtRevised (cert : Rate.EnergyCertificate_split) (low : LowCertificateRevised)
    (he : EHAt (level fineIndex)) (hS : Tendsto S v atTop) (bad : ∀ i,Bad (S i)) :
    ∀ᶠ i in (v:Filter ℕ),((board (S i)).switched d).eval lowFee≤3/2 := by
  have hX : ∀ᶠ i in (v:Filter ℕ),GoodBase (S i) := Eventually.of_forall fun i=>(bad i).1
  obtain ⟨c,hc,hm⟩ := actualMomentsSplit cert he hS bad true
  obtain ⟨g,hg,hn⟩ := actualMomentsSplit cert he hS bad false
  have hp := Board.switch_basic (E:=fun i=>board (S i)) hS true d_pos (by norm_num [d])
  have hq := Board.switch_basic (E:=fun i=>board (S i)) hS false d_pos (by norm_num [d])
  have ht (s : Bool) := switchedAt he hS hX s (show 0<K497.gap/400 by have := gap_pos;positivity)
    fine_guard (by norm_num [K497.gap,K497.edge,Four.dy,d])
  have hbc := charge_event hc hm hp.unit hp.pos reverseFacing b_pos
    (show b≤K497.gap by rw [gap_eq];norm_num [b,ρ,edge]) (by linarith [d_pos] : 0<2*d)
    rough_guard (by norm_num [b,d]) broadSmooth.continuous (ht true) low.broadCert
  have hrc := charge_event hg hn hq.unit hq.pos forwardFacing b_pos
    (show b≤K497.gap by rw [gap_eq];norm_num [b,ρ,edge]) (by linarith [d_pos] : 0<2*d)
    rough_guard (by norm_num [b,d]) reflectSmooth.continuous (ht false) low.reflectCert
  have hra : 2*d≤Four.dy 36/400 := by norm_num [d,Four.dy]
  have hbp := partner_event broadRegular broadEnergy low.broadRef hp.unit hp.pos reverseFacing
    (by linarith [d_pos] : 0<2*d) hra (rankGuardAt he hS hX true)
  have hrp := partner_event reflectRegular reflectEnergy low.reflectRef hq.unit hq.pos forwardFacing
    (by linarith [d_pos] : 0<2*d) hra (rankGuardAt he hS hX false)
  filter_upwards [hbc,hrc,hbp,hrp] with i hbc hrc hbp hrp
  exact low_numeric_revised hbc hrc hbp hrp

theorem retainAtRevised (cert : Rate.EnergyCertificate_split) (low : LowCertificateRevised)
    (he : EHAt (level fineIndex)) (hS : Tendsto S v atTop) (bad : ∀ i,Bad (S i))
    (hsmall : ∀ᶠ i in (v:Filter ℕ),((board (S i)).switched d).eval K497.small≤601/1000+1/16)
    (hhigh : ∀ w,K497.gap≤Limit.inner w → (168<(first w).length ∨168<(last w).length) → |blend w|≤hi w) :
    ∀ᶠ i in (v:Filter ℕ),5/16≤(trim K497.gap ((board (S i)).switched d)).eval blend := by
  have hX : ∀ᶠ i in (v:Filter ℕ),GoodBase (S i) := Eventually.of_forall fun i=>(bad i).1
  exact retain_event_revised (Board.switch_basic (E:=fun i=>board (S i)) hS false d_pos (by norm_num [d])).pos
    (signedAt he hS hX) hsmall (lowAtRevised cert low he hS bad) hi_nn hhigh (highAt he hS hX)

#print axioms lowAtRevised
#print axioms retainAtRevised
end EHReflect.Resolution.K497Integration
