import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartR1280 : sumNR 8 (fun i=>nearRow true (1280+i))=0 := by rfl
theorem nearPartR1288 : sumNR 8 (fun i=>nearRow true (1288+i))=0 := by rfl
theorem nearPartR1296 : sumNR 8 (fun i=>nearRow true (1296+i))=0 := by rfl
theorem nearPartR1304 : sumNR 8 (fun i=>nearRow true (1304+i))=0 := by rfl
theorem nearPartR1312 : sumNR 8 (fun i=>nearRow true (1312+i))=0 := by rfl
theorem nearPartR1320 : sumNR 8 (fun i=>nearRow true (1320+i))=0 := by rfl
theorem nearPartR1328 : sumNR 8 (fun i=>nearRow true (1328+i))=0 := by rfl
theorem nearPartR1336 : sumNR 8 (fun i=>nearRow true (1336+i))=0 := by rfl
theorem nearPartR1344 : sumNR 8 (fun i=>nearRow true (1344+i))=0 := by rfl
theorem nearPartR1352 : sumNR 8 (fun i=>nearRow true (1352+i))=0 := by rfl
theorem nearGroupR1280 : sumNR 80 (fun i=>nearRow true (1280+i))=0 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartR1352
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartR1344
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartR1336
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartR1328
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartR1320
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartR1312
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartR1304
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartR1296
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartR1288
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartR1280]
end EHReflect.Resolution.K497
