import EHReflect.K497K2RunRowsB180
import EHReflect.K497K2RunConsB
namespace EHReflect.Resolution.K497
set_option maxRecDepth 2000
set_option maxHeartbeats 0
theorem okTailB183 : blocksOK false 400 blocksB183 := by trivial
theorem billTailB183 : blockBill k2Qfast2 blocksB183=0 := by rfl
theorem okTailB182 : blocksOK false 399 blocksB182 := ok_consB false 399 400 blockB182 blocksB183 (by rfl) okB182 okTailB183
theorem billTailB182 : blockBill k2Qfast2 blocksB182=0 :=
  blockBill_consB k2Qfast2 blockB182 blocksB183 0 0 0 rowB182 billTailB183 (by rfl)
theorem okTailB181 : blocksOK false 398 blocksB181 := ok_consB false 398 399 blockB181 blocksB182 (by rfl) okB181 okTailB182
theorem billTailB181 : blockBill k2Qfast2 blocksB181=0 :=
  blockBill_consB k2Qfast2 blockB181 blocksB182 0 0 0 rowB181 billTailB182 (by rfl)
theorem okTailB180 : blocksOK false 397 blocksB180 := ok_consB false 397 398 blockB180 blocksB181 (by rfl) okB180 okTailB181
theorem billTailB180 : blockBill k2Qfast2 blocksB180=0 :=
  blockBill_consB k2Qfast2 blockB180 blocksB181 0 0 0 rowB180 billTailB181 (by rfl)
end EHReflect.Resolution.K497
