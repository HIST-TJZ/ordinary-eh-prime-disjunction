import EHReflect.K497PositiveAt
import EHReflect.ABudgetFlipFrontAt
import EHReflect.K497WideOpp
import EHReflect.K497RoundedRetain
import EHReflect.K497PartnerRows
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 3000
namespace EHReflect.Resolution.K497Integration
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
variable {v : Ultrafilter ℕ} {S : ℕ → ℕ}

theorem gap_eq : K497.gap=ρ := by norm_num [K497.gap,K497.edge,ρ,edge,Four.dy]
theorem fine_guard : f≤K497.gap/400 := by rw [gap_eq,fine_eq];norm_num [ρ,edge]
theorem rough_guard : 2*d≤K497.gap/400 := by rw [gap_eq];exact d_lt

theorem switchedAt (he : EHAt (level fineIndex)) (hS : Tendsto S v atTop)
    (hX : ∀ᶠ i in (v : Filter ℕ),GoodBase (S i)) (s : Bool) {b' : ℝ}
    (hb : 0<b') (hf : f≤b') (hroom : b'+2*d<1/12) :
    UpperRanks v (fun i => (board (S i)).switched d) (choice s) (choice (!s)) b' (2*d) Sharp.allowance := by
  have hδ := hf.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ)≤2) d_pos.le))
  exact SizedLimit.rank_upper_at_level (o:=.reverse s d) (supported n_ge he hδ)
    ⟨d_pos,by norm_num [d]⟩ Sharp.guardEventually hS hX hb
    (by linarith only [hroom,d_pos]) Sharp.priced

theorem projectionAt (he : EHAt (level fineIndex)) (hS : Tendsto S v atTop)
    (hX : ∀ᶠ i in (v : Filter ℕ),GoodBase (S i)) (s : Bool) :
    OpenRows v (fun i=>trim K497.gap ((board (S i)).switched d)) (choice s) (choice (!s)) (200*Sharp.allowance) := by
  have hp := Board.switch_basic (E:=fun i => board (S i)) hS s d_pos (by norm_num [d])
  have ht : 0<2*d := by linarith [d_pos]
  have hu := trim_upper K497.gap_lt.le ht rough_guard Sharp.allowNN (choice_facing s) hp.pos hp.unit
    (fun b' hd hh => switchedAt he hS hX s (ht.trans_le (rough_guard.trans hd)) (fine_guard.trans hd) hh)
  exact hu.openRows Sharp.allowNN (choice_facing s) (hp.pos.mono fun _ hi=>trim_pos K497.gap hi)
    (trim_unit K497.gap hp.unit)

theorem signedAt (he : EHAt (level fineIndex)) (hS : Tendsto S v atTop)
    (hX : ∀ᶠ i in (v : Filter ℕ),GoodBase (S i)) :
    Tendsto (fun i=>((board (S i)).switched d).eval K497.blend) v (𝓝 (5/2)) :=
  K497.signed (supported n_ge he (show f≤K497.edge by rw [fine_eq];norm_num [K497.edge]))
    hS hX d_pos (by norm_num [d]) (by norm_num [d,K497.edge])

theorem terminalAt (he : EHAt (level fineIndex)) (hS : Tendsto S v atTop)
    (bad : ∀ i, Bad (S i))
    (hret : ∀ᶠ i in (v : Filter ℕ),5/16≤(trim K497.gap ((board (S i)).switched d)).eval K497.blend) :
    False := by
  have hX : ∀ᶠ i in (v : Filter ℕ),GoodBase (S i) := Eventually.of_forall fun i=>(bad i).1
  obtain ⟨c,hc⟩ := ABudgetFlip.from_front_at n_ge he hS bad (show 1≤6 by decide)
    (show f≤width (2^6) by rw [fine_eq];norm_num [Path.width,Path.rad])
  have hB : ABudgetOppSplit.Budget 6 36 10 62 163 := by constructor <;> decide
  exact K497.upper hB (show 36+1≤37 by decide) (show 37+6≤64*6 by decide)
    (show 6+20+64*6+8+5*(36+37+4)+5≤2^10 by decide)
    hc hS K497.gap_down K497.gap_lt d_pos (by norm_num [d])
    (show width (2^6)≤d by norm_num [Path.width,Path.rad,d])
    (projectionAt he hS hX false) hret

#print axioms switchedAt
#print axioms projectionAt
#print axioms signedAt
#print axioms terminalAt
end EHReflect.Resolution.K497Integration
