import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartR240 : sumNR 8 (fun i=>nearRow true (240+i))=0 := by rfl
theorem nearPartR248 : sumNR 8 (fun i=>nearRow true (248+i))=0 := by rfl
theorem nearPartR256 : sumNR 8 (fun i=>nearRow true (256+i))=0 := by rfl
theorem nearPartR264 : sumNR 8 (fun i=>nearRow true (264+i))=0 := by rfl
theorem nearPartR272 : sumNR 8 (fun i=>nearRow true (272+i))=0 := by rfl
theorem nearPartR280 : sumNR 8 (fun i=>nearRow true (280+i))=0 := by rfl
theorem nearPartR288 : sumNR 8 (fun i=>nearRow true (288+i))=0 := by rfl
theorem nearPartR296 : sumNR 8 (fun i=>nearRow true (296+i))=0 := by rfl
theorem nearPartR304 : sumNR 8 (fun i=>nearRow true (304+i))=0 := by rfl
theorem nearPartR312 : sumNR 8 (fun i=>nearRow true (312+i))=0 := by rfl
theorem nearGroupR240 : sumNR 80 (fun i=>nearRow true (240+i))=0 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartR312
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartR304
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartR296
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartR288
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartR280
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartR272
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartR264
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartR256
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartR248
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartR240]
end EHReflect.Resolution.K497
