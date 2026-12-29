import EHReflect.K91OrientedSlab
import EHReflect.K91SlabFiniteMerged
noncomputable section
namespace EHReflect.Resolution.K91
open EHReflect EHReflect.Limit EHReflect.Moments EHReflect.Four EHReflect.Arithmetic EHReflect.Resolution.K91Hybrid Filter Topology MeasureTheory Finset Set
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

theorem active_live {w : Pair} (hw : w∈orientedActive (d:ℝ) (t:ℝ) (tau:ℝ)) :
    liveRank w := by
  obtain ⟨⟨hl,hx⟩,hp,ht⟩:=hw
  change firstVal (first w)∈Ioc (d:ℝ) (2*(d:ℝ)) at hx
  exact ⟨hl,hx.1.le,hx.2,hp,ht⟩

theorem active_point (w : Pair) (k : ℕ) (hk:k=1∨k=2) :
    (orientedActive (d:ℝ) (t:ℝ) (tau:ℝ)).indicator
      (marked first last (f:ℝ) 2 (if k=1 then (fun _=>1) else List.prod)) w ≤
      maskedCore liveRank k w := by
  classical
  by_cases hw : w∈orientedActive (d:ℝ) (t:ℝ) (tau:ℝ)
  · rw [indicator_of_mem hw,maskedCore,if_pos (active_live hw),marked,if_pos (show (first w).length=2+1 from hw.1.1)]
    have hf : (0:ℝ)<(f:ℝ) := by norm_num [f]
    have hf1 : (f:ℝ)≤1 := by norm_num [f]
    have hft : (f:ℝ)≤(tau:ℝ) := by norm_num [f,tau]
    rw [square_rough hf hf1 (hft.trans hw.2.2)]
    rcases hk with rfl|rfl <;> norm_num [Nat.factorial,pow_two,mul_assoc]
  · rw [indicator_of_not_mem hw]
    exact maskedCore_nn _ _ _


#print axioms active_live
#print axioms active_point
end EHReflect.Resolution.K91
