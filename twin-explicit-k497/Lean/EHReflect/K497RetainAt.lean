import EHReflect.K497ActualMoments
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

structure LowCertificate : Prop where
  broadCert : ProfileCert broad 10 (38/10) (35/1000) (Four.dy 88)
  reflectCert : ProfileCert reflect 11 (1413/100) (141/1000) ((3/4)*Four.dy 50)
  broadRef : rankedRef 168 (K497.gap/2) 1 broad≤4/3
  reflectRef : rankedRef 168 (K497.gap/2) 1 reflect≤5/3

theorem rankGuardAt (he : EHAt (level fineIndex)) (hS : Tendsto S v atTop)
    (hX : ∀ᶠ i in (v:Filter ℕ),GoodBase (S i)) (s : Bool) :
    ∀ i∈range 37,∀ n∈range 168,UpperRanks v (fun j=>(board (S j)).switched d)
      (choice s) (choice (!s)) (guard51 i n) (2*d) Sharp.allowance := by
  intro i hi n hn
  have hl := guard51_lower (show 12≤36 by decide) (Nat.lt_succ_iff.mp (mem_range.mp hi))
    (show n<512 from (mem_range.mp hn).trans (by decide))
  exact switchedAt he hS hX s (guard51_pos _ _)
    ((show f≤Four.dy 36/400 by rw [fine_eq];norm_num [Four.dy]).trans hl)
    (by have h := guard51_le i n
        have hx : guard51 i n≤1/51 := (min_le_right _ _).trans
          (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<51) (by nlinarith [show (0:ℝ)≤n from Nat.cast_nonneg n]))
        linarith only [hx,show 2*d<1/100 by norm_num [d]])

theorem lowAt (cert : Rate.EnergyCertificate) (low : LowCertificate)
    (he : EHAt (level fineIndex)) (hS : Tendsto S v atTop) (bad : ∀ i,Bad (S i)) :
    ∀ᶠ i in (v:Filter ℕ),((board (S i)).switched d).eval lowFee≤7/5 := by
  have hX : ∀ᶠ i in (v:Filter ℕ),GoodBase (S i) := Eventually.of_forall fun i=>(bad i).1
  obtain ⟨c,hc,hm⟩ := actualMoments cert he hS bad true
  obtain ⟨g,hg,hn⟩ := actualMoments cert he hS bad false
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
  exact low_numeric_rounded (hbc.trans (by norm_num [R497,Four.dy]))
    (hrc.trans (by norm_num [R497,Four.dy])) (hbp.trans (by norm_num)) (hrp.trans (by norm_num))

def hi : Pair→ℝ := fun w=>highEnvelope K497.gap first last w+highEnvelope K497.gap last first w
theorem hi_nn (w : Pair) : 0≤hi w := add_nonneg (highEnvelope_nn _ _ _ _) (highEnvelope_nn _ _ _ _)
theorem highAt (he : EHAt (level fineIndex)) (hS : Tendsto S v atTop)
    (hX : ∀ᶠ i in (v:Filter ℕ),GoodBase (S i)) :
    ∀ᶠ i in (v:Filter ℕ),((board (S i)).switched d).eval hi≤1/128 := by
  have hp := Board.switch_basic (E:=fun i=>board (S i)) hS false d_pos (by norm_num [d])
  have hq := Board.switch_basic (E:=fun i=>board (S i)) hS true d_pos (by norm_num [d])
  have ht (s : Bool) := switchedAt he hS hX s (show 0<K497.gap/400 by have := gap_pos;positivity)
    fine_guard (by norm_num [K497.gap,K497.edge,Four.dy,d])
  have h1 := high_event gap_down gap_lt.le hp.unit hp.pos forwardFacing
    (by linarith [d_pos] : 0<2*d) rough_guard (ht false)
  have h2 := high_event gap_down gap_lt.le hq.unit hq.pos reverseFacing
    (by linarith [d_pos] : 0<2*d) rough_guard (ht true)
  filter_upwards [h1,h2] with i h1 h2
  unfold hi
  change ((board (S i)).switched d).eval (highEnvelope K497.gap first last + highEnvelope K497.gap last first)≤1/128
  rw [Row.add]
  change ((board (S i)).switched d).eval (highEnvelope K497.gap first last)≤1/256 at h1
  change ((board (S i)).switched d).eval (highEnvelope K497.gap last first)≤1/256 at h2
  linarith only [h1,h2]

theorem retainAt (cert : Rate.EnergyCertificate) (low : LowCertificate)
    (he : EHAt (level fineIndex)) (hS : Tendsto S v atTop) (bad : ∀ i,Bad (S i))
    (hsmall : ∀ᶠ i in (v:Filter ℕ),((board (S i)).switched d).eval K497.small≤601/1000+1/16)
    (hhigh : ∀ w,K497.gap≤Limit.inner w → (168<(first w).length ∨168<(last w).length) → |blend w|≤hi w) :
    ∀ᶠ i in (v:Filter ℕ),5/16≤(trim K497.gap ((board (S i)).switched d)).eval blend := by
  have hX : ∀ᶠ i in (v:Filter ℕ),GoodBase (S i) := Eventually.of_forall fun i=>(bad i).1
  exact retain_event_rounded (Board.switch_basic (E:=fun i=>board (S i)) hS false d_pos (by norm_num [d])).pos
    (signedAt he hS hX) hsmall (lowAt cert low he hS bad) hi_nn hhigh (highAt he hS hX)

#print axioms lowAt
#print axioms highAt
#print axioms retainAt
end EHReflect.Resolution.K497Integration
