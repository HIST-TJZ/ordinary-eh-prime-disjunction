import EHReflect.K497K2RunRowsR0
import EHReflect.K497K2RunConsR
import EHReflect.K497K2RunMergeR12
namespace EHReflect.Resolution.K497
set_option maxRecDepth 2000
set_option maxHeartbeats 0
theorem okTailR11 : blocksOK true 519 blocksR11 := ok_consR true 519 520 blockR11 blocksR12 (by rfl) okR11 okTailR12
theorem billTailR11 : blockBill k2Qfast2 blocksR11=11484507711040350883517275 :=
  blockBill_consR k2Qfast2 blockR11 blocksR12 31661174780666395921129 11452846536259684487596146 11484507711040350883517275 rowR11 billTailR12 (by rfl)
theorem okTailR10 : blocksOK true 518 blocksR10 := ok_consR true 518 519 blockR10 blocksR11 (by rfl) okR10 okTailR11
theorem billTailR10 : blockBill k2Qfast2 blocksR10=11514787681404987196886727 :=
  blockBill_consR k2Qfast2 blockR10 blocksR11 30279970364636313369452 11484507711040350883517275 11514787681404987196886727 rowR10 billTailR11 (by rfl)
theorem okTailR9 : blocksOK true 517 blocksR9 := ok_consR true 517 518 blockR9 blocksR10 (by rfl) okR9 okTailR10
theorem billTailR9 : blockBill k2Qfast2 blocksR9=11543590888401808433665335 :=
  blockBill_consR k2Qfast2 blockR9 blocksR10 28803206996821236778608 11514787681404987196886727 11543590888401808433665335 rowR9 billTailR10 (by rfl)
theorem okTailR8 : blocksOK true 516 blocksR8 := ok_consR true 516 517 blockR8 blocksR9 (by rfl) okR8 okTailR9
theorem billTailR8 : blockBill k2Qfast2 blocksR8=11571138423486307079837211 :=
  blockBill_consR k2Qfast2 blockR8 blocksR9 27547535084498646171876 11543590888401808433665335 11571138423486307079837211 rowR8 billTailR9 (by rfl)
theorem okTailR7 : blocksOK true 515 blocksR7 := ok_consR true 515 516 blockR7 blocksR8 (by rfl) okR7 okTailR8
theorem billTailR7 : blockBill k2Qfast2 blocksR7=11597412045514899298348689 :=
  blockBill_consR k2Qfast2 blockR7 blocksR8 26273622028592218511478 11571138423486307079837211 11597412045514899298348689 rowR7 billTailR8 (by rfl)
theorem okTailR6 : blocksOK true 514 blocksR6 := ok_consR true 514 515 blockR6 blocksR7 (by rfl) okR6 okTailR7
theorem billTailR6 : blockBill k2Qfast2 blocksR6=11622591840939596961123913 :=
  blockBill_consR k2Qfast2 blockR6 blocksR7 25179795424697662775224 11597412045514899298348689 11622591840939596961123913 rowR6 billTailR7 (by rfl)
theorem okTailR5 : blocksOK true 513 blocksR5 := ok_consR true 513 514 blockR5 blocksR6 (by rfl) okR5 okTailR6
theorem billTailR5 : blockBill k2Qfast2 blocksR5=11646716012076606490069745 :=
  blockBill_consR k2Qfast2 blockR5 blocksR6 24124171137009528945832 11622591840939596961123913 11646716012076606490069745 rowR5 billTailR6 (by rfl)
theorem okTailR4 : blocksOK true 512 blocksR4 := ok_consR true 512 513 blockR4 blocksR5 (by rfl) okR4 okTailR5
theorem billTailR4 : blockBill k2Qfast2 blocksR4=11669904723656617334832995 :=
  blockBill_consR k2Qfast2 blockR4 blocksR5 23188711580010844763250 11646716012076606490069745 11669904723656617334832995 rowR4 billTailR5 (by rfl)
theorem okTailR3 : blocksOK true 511 blocksR3 := ok_consR true 511 512 blockR3 blocksR4 (by rfl) okR3 okTailR4
theorem billTailR3 : blockBill k2Qfast2 blocksR3=11692219324638236972971213 :=
  blockBill_consR k2Qfast2 blockR3 blocksR4 22314600981619638138218 11669904723656617334832995 11692219324638236972971213 rowR3 billTailR4 (by rfl)
theorem okTailR2 : blocksOK true 510 blocksR2 := ok_consR true 510 511 blockR2 blocksR3 (by rfl) okR2 okTailR3
theorem billTailR2 : blockBill k2Qfast2 blocksR2=11713733378776890807211001 :=
  blockBill_consR k2Qfast2 blockR2 blocksR3 21514054138653834239788 11692219324638236972971213 11713733378776890807211001 rowR2 billTailR3 (by rfl)
theorem okTailR1 : blocksOK true 500 blocksR1 := ok_consR true 500 510 blockR1 blocksR2 (by rfl) okR1 okTailR2
theorem billTailR1 : blockBill k2Qfast2 blocksR1=11894957843505888814396700 :=
  blockBill_consR k2Qfast2 blockR1 blocksR2 181224464728998007185699 11713733378776890807211001 11894957843505888814396700 rowR1 billTailR2 (by rfl)
theorem okTailR0 : blocksOK true 0 blocksR0 := ok_consR true 0 500 blockR0 blocksR1 (by rfl) okR0 okTailR1
theorem billTailR0 : blockBill k2Qfast2 blocksR0=13488793970038960042670144 :=
  blockBill_consR k2Qfast2 blockR0 blocksR1 1593836126533071228273444 11894957843505888814396700 13488793970038960042670144 rowR0 billTailR1 (by rfl)
end EHReflect.Resolution.K497
