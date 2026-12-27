import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartR1360 : sumNR 8 (fun i=>nearRow true (1360+i))=0 := by rfl
theorem nearPartR1368 : sumNR 8 (fun i=>nearRow true (1368+i))=0 := by rfl
theorem nearPartR1376 : sumNR 8 (fun i=>nearRow true (1376+i))=0 := by rfl
theorem nearPartR1384 : sumNR 8 (fun i=>nearRow true (1384+i))=0 := by rfl
theorem nearPartR1392 : sumNR 8 (fun i=>nearRow true (1392+i))=0 := by rfl
theorem nearPartR1400 : sumNR 8 (fun i=>nearRow true (1400+i))=0 := by rfl
theorem nearPartR1408 : sumNR 8 (fun i=>nearRow true (1408+i))=0 := by rfl
theorem nearPartR1416 : sumNR 8 (fun i=>nearRow true (1416+i))=0 := by rfl
theorem nearPartR1424 : sumNR 8 (fun i=>nearRow true (1424+i))=0 := by rfl
theorem nearPartR1432 : sumNR 8 (fun i=>nearRow true (1432+i))=0 := by rfl
theorem nearGroupR1360 : sumNR 80 (fun i=>nearRow true (1360+i))=0 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartR1432
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartR1424
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartR1416
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartR1408
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartR1400
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartR1392
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartR1384
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartR1376
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartR1368
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartR1360]
end EHReflect.Resolution.K497
