import EHReflect.K497K2RunMergeR0
import EHReflect.K497K2NearNumeric
namespace EHReflect.Resolution.K497
set_option maxRecDepth 2000
set_option maxHeartbeats 0
theorem billTotalR : k2Bill true=14385684515838980961785130 := by
  rw [k2Bill_split,nearTotalR]
  have h := blockBill_correct true 0 blocksR0 okTailR0
  rw [lenR,←k2Qfast2_fun,billTailR0] at h
  have hm : k2M true=1600 := rfl
  rw [hm,h]
#print axioms billTotalR
end EHReflect.Resolution.K497
