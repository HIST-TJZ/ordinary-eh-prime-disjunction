import EHReflect.K497K2RunMergeB0
import EHReflect.K497K2NearNumeric
namespace EHReflect.Resolution.K497
set_option maxRecDepth 2000
set_option maxHeartbeats 0
theorem billTotalB : k2Bill false=4653298005000812947148295 := by
  rw [k2Bill_split,nearTotalB]
  have h := blockBill_correct false 0 blocksB0 okTailB0
  rw [lenB,←k2Qfast2_fun,billTailB0] at h
  have hm : k2M false=400 := rfl
  rw [hm,h]
#print axioms billTotalB
end EHReflect.Resolution.K497
