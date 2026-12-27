import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartR320 : sumNR 8 (fun i=>nearRow true (320+i))=0 := by rfl
theorem nearPartR328 : sumNR 8 (fun i=>nearRow true (328+i))=0 := by rfl
theorem nearPartR336 : sumNR 8 (fun i=>nearRow true (336+i))=0 := by rfl
theorem nearPartR344 : sumNR 8 (fun i=>nearRow true (344+i))=0 := by rfl
theorem nearPartR352 : sumNR 8 (fun i=>nearRow true (352+i))=0 := by rfl
theorem nearPartR360 : sumNR 8 (fun i=>nearRow true (360+i))=0 := by rfl
theorem nearPartR368 : sumNR 8 (fun i=>nearRow true (368+i))=0 := by rfl
theorem nearPartR376 : sumNR 8 (fun i=>nearRow true (376+i))=0 := by rfl
theorem nearPartR384 : sumNR 8 (fun i=>nearRow true (384+i))=0 := by rfl
theorem nearPartR392 : sumNR 8 (fun i=>nearRow true (392+i))=0 := by rfl
theorem nearGroupR320 : sumNR 80 (fun i=>nearRow true (320+i))=0 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartR392
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartR384
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartR376
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartR368
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartR360
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartR352
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartR344
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartR336
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartR328
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartR320]
end EHReflect.Resolution.K497
