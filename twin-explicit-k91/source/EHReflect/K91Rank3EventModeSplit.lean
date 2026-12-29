import EHReflect.K91Rank3Scalar
import EHReflect.K91Rank3FixedMajor
import EHReflect.K91Rank3Case
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Limit Finset Filter Topology
open DirectMark224 Resolution.Aux224
private abbrev dLocal91 : ℝ := (Resolution.K91.d:ℝ)
private abbrev oLocal91 : Mode := Mode.reverse false dLocal91

theorem rank3_abs_bound_mode_split91 {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
    (he : EHAt (2^91)) (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u:Filter ι),GoodBase (S i)) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ i in (u:Filter ι),(oLocal91.row (board (S i))).eval
      (fun z=>anyRankAbs91 3 broadMixed91 (oLocal91.a z) (oLocal91.c z))≤C := by
  apply rank3_sum_bound91 _ (fun i j=>Batch.incomeGeneric aux (absBatch91 (S i) (1/100) 1 1 broadMixed91 j)
    false (boundaryPay91 (2/3) (1/2) false) (1/20) oLocal91 (S i) 2)
    (fun j=>(101/100)/(1/20)*absE91 (326/10) 142000 (1/100) 1 1 1 j*(2/3)^2+1)
    (K:=(((3-1:ℕ).factorial):ℝ)) (by norm_num)
  · exact rank3_case91 he hS hX
  · filter_upwards [hS.eventually (log_gap_zero.eventually (gt_mem_nhds (show (0:ℝ)<1/10 by norm_num)))] with i hi
    exact rank3_major_fixed91 hi.le
#print axioms rank3_abs_bound_mode_split91
end EHReflect.Arithmetic.Frozen91
