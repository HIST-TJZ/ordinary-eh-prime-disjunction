import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartR560 : sumNR 8 (fun i=>nearRow true (560+i))=8448012305158635252497 := by rfl
theorem nearPartR568 : sumNR 8 (fun i=>nearRow true (568+i))=1495949973910689760102 := by rfl
theorem nearPartR576 : sumNR 8 (fun i=>nearRow true (576+i))=3088976056366283206342 := by rfl
theorem nearPartR584 : sumNR 8 (fun i=>nearRow true (584+i))=5664004462132510882905 := by rfl
theorem nearPartR592 : sumNR 8 (fun i=>nearRow true (592+i))=7660771355466148039452 := by rfl
theorem nearPartR600 : sumNR 8 (fun i=>nearRow true (600+i))=9839436258121293782411 := by rfl
theorem nearPartR608 : sumNR 8 (fun i=>nearRow true (608+i))=12518124630654581446804 := by rfl
theorem nearPartR616 : sumNR 8 (fun i=>nearRow true (616+i))=16539767485330097225124 := by rfl
theorem nearPartR624 : sumNR 8 (fun i=>nearRow true (624+i))=22340420241432265748328 := by rfl
theorem nearPartR632 : sumNR 8 (fun i=>nearRow true (632+i))=29206589991797278060392 := by rfl
theorem nearGroupR560 : sumNR 80 (fun i=>nearRow true (560+i))=116802052760369783404357 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartR632
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartR624
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartR616
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartR608
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartR600
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartR592
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartR584
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartR576
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartR568
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartR560]
end EHReflect.Resolution.K497
