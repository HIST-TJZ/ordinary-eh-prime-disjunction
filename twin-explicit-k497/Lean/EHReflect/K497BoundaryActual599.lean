import EHReflect.K497BoundaryTotal599
import EHReflect.K497PointMass
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff
open Short SizedLimit
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

variable {v : Ultrafilter ℕ} {S : ℕ→ℕ} {d : ℝ}
theorem absPair_exact599 (hd : 0<d) (hd' : d≤1/12) (X : ℕ) :
    ((board X).switched d).eval absPair=(Mode.reverse false d).count (board X)
      (pairTail X gap narrow broad) := by
  have he : absPair = displaced narrow gap 0 := rfl
  rw [he,displacedCount hd hd']
  simp only [add_zero]

theorem absPair_event599 (c : BoundaryNorm599) (he : EHAt (stride edge))
    (hS : Tendsto S v atTop) (hX : ∀ᶠ i in (v:Filter ℕ),GoodBase (S i))
    (hd : 0<d) (hd' : d≤1/12) (hrough : 2*d≤edge/2) :
    ∀ᶠ i in (v:Filter ℕ),((board (S i)).switched d).eval absPair≤601/1000 := by
  obtain ⟨B,hB⟩ := narrowProfile599
  obtain ⟨C,hC⟩ := broadProfile
  obtain ⟨KB,hKB⟩ := smooth_cost narrowSmooth (show ∀ x,1<x→narrow x=0 from fun x hx=>by unfold narrow;apply profile_zero (by norm_num);linarith) 7
  obtain ⟨KC,hKC⟩ := smooth_cost broadSmooth (show ∀ x,1<x→broad x=0 from fun x hx=>broadZero (by linarith)) 7
  let o := Mode.reverse false d
  have ho : o.Allowed := ⟨hd,hd'⟩
  have hl : o.loss=2*d := rfl
  have hp : 2*(7/16:ℝ)+3*edge≤1-o.loss-edge := by norm_num [edge] at hrough ⊢;rw [hl];linarith
  have hq : 2*(1/4:ℝ)+3*edge≤1-o.loss-edge := by norm_num [edge] at hrough ⊢;rw [hl];linarith
  have hf := norm_event599 hB hKB narrowEnergy (fun _ ht=>narrow_quotient599 c ht)
  have hg := norm_event599 hC hKC (broadEnergy.trans (by norm_num)) (fun _ ht=>broad_quotient599 c ht)
  have heF := (Test.totalRapid_at_level he 0).to_zero.const_mul (B^2)
  have heG := (Test.totalRapid_at_level he 0).to_zero.const_mul (C^2)
  rw [mul_zero] at heF heG
  filter_upwards [hX,hS.eventually (PairRoom.eventual_at_level he ho edge_pos (by norm_num [edge])),
    hS.eventually Sharp.guardEventually,hS.eventually (K497Integration.Rate.mass_uniform he),hS.eventually hf,hS.eventually hg,
    hS.eventually (heF.eventually (gt_mem_nhds zero_lt_one)),
    hS.eventually (heG.eventually (gt_mem_nhds zero_lt_one))] with i hi hs hguard hmass hf hg heF heG
  rw [absPair_exact599 hd hd',show gap=bandTop edge 14/4 by norm_num [gap,bandTop,dy]]
  exact (totalWide599 (show (0:ℝ)<3 by norm_num) (hs hi) hguard hB hC hmass hf hg heF.le heG.le hp hq (J:=14) (by decide)).trans
    (by norm_num [wideCost599,wideUnit599,edge,dy])

#print axioms absPair_exact599
#print axioms absPair_event599
end EHReflect.Resolution.K497

namespace EHReflect.Resolution.K497Integration
open Filter Topology Limit Arithmetic Short
theorem boundary_from_norm599 (c : K497.BoundaryNorm599) : BoundaryCertificate := by
  constructor
  intro v S he hS hX
  have hh := supported n_ge he (show f≤K497.edge by rw [fine_eq];norm_num [K497.edge])
  have hp := Board.switch_basic (E:=fun i=>board (S i)) hS false d_pos (by norm_num [d])
  have hrough : 2*d≤K497.edge/2 := by norm_num [d,K497.edge]
  have ht := K497.genuineTailWide hh hS hX d_pos (by norm_num [d]) hrough hp.pos hp.unit
  have hb := K497.absPair_event599 c hh hS hX d_pos (by norm_num [d]) hrough
  filter_upwards [ht,hb] with i hi hj
  exact hi.trans (add_le_add_right hj _)
#print axioms boundary_from_norm599
end EHReflect.Resolution.K497Integration
