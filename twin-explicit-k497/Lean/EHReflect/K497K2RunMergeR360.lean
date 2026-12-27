import EHReflect.K497K2RunRowsR360
import EHReflect.K497K2RunConsR
namespace EHReflect.Resolution.K497
set_option maxRecDepth 2000
set_option maxHeartbeats 0
theorem okTailR367 : blocksOK true 1600 blocksR367 := by trivial
theorem billTailR367 : blockBill k2Qfast2 blocksR367=0 := by rfl
theorem okTailR366 : blocksOK true 1100 blocksR366 := ok_consR true 1100 1600 blockR366 blocksR367 (by rfl) okR366 okTailR367
theorem billTailR366 : blockBill k2Qfast2 blocksR366=0 :=
  blockBill_consR k2Qfast2 blockR366 blocksR367 0 0 0 rowR366 billTailR367 (by rfl)
theorem okTailR365 : blocksOK true 1090 blocksR365 := ok_consR true 1090 1100 blockR365 blocksR366 (by rfl) okR365 okTailR366
theorem billTailR365 : blockBill k2Qfast2 blocksR365=68177510907824708 :=
  blockBill_consR k2Qfast2 blockR365 blocksR366 68177510907824708 0 68177510907824708 rowR365 billTailR366 (by rfl)
theorem okTailR364 : blocksOK true 1089 blocksR364 := ok_consR true 1089 1090 blockR364 blocksR365 (by rfl) okR364 okTailR365
theorem billTailR364 : blockBill k2Qfast2 blocksR364=80413820841432122 :=
  blockBill_consR k2Qfast2 blockR364 blocksR365 12236309933607414 68177510907824708 80413820841432122 rowR364 billTailR365 (by rfl)
theorem okTailR363 : blocksOK true 1088 blocksR363 := ok_consR true 1088 1089 blockR363 blocksR364 (by rfl) okR363 okTailR364
theorem billTailR363 : blockBill k2Qfast2 blocksR363=94690372648709433 :=
  blockBill_consR k2Qfast2 blockR363 blocksR364 14276551807277311 80413820841432122 94690372648709433 rowR363 billTailR364 (by rfl)
theorem okTailR362 : blocksOK true 1087 blocksR362 := ok_consR true 1087 1088 blockR362 blocksR363 (by rfl) okR362 okTailR363
theorem billTailR362 : blockBill k2Qfast2 blocksR362=137440617662182665 :=
  blockBill_consR k2Qfast2 blockR362 blocksR363 42750245013473232 94690372648709433 137440617662182665 rowR362 billTailR363 (by rfl)
theorem okTailR361 : blocksOK true 1086 blocksR361 := ok_consR true 1086 1087 blockR361 blocksR362 (by rfl) okR361 okTailR362
theorem billTailR361 : blockBill k2Qfast2 blocksR361=207333276440788785 :=
  blockBill_consR k2Qfast2 blockR361 blocksR362 69892658778606120 137440617662182665 207333276440788785 rowR361 billTailR362 (by rfl)
theorem okTailR360 : blocksOK true 1085 blocksR360 := ok_consR true 1085 1086 blockR360 blocksR361 (by rfl) okR360 okTailR361
theorem billTailR360 : blockBill k2Qfast2 blocksR360=628654334109363520 :=
  blockBill_consR k2Qfast2 blockR360 blocksR361 421321057668574735 207333276440788785 628654334109363520 rowR360 billTailR361 (by rfl)
end EHReflect.Resolution.K497
