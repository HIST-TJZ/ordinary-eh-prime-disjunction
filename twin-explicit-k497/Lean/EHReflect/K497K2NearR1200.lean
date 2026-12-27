import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartR1200 : sumNR 8 (fun i=>nearRow true (1200+i))=0 := by rfl
theorem nearPartR1208 : sumNR 8 (fun i=>nearRow true (1208+i))=0 := by rfl
theorem nearPartR1216 : sumNR 8 (fun i=>nearRow true (1216+i))=0 := by rfl
theorem nearPartR1224 : sumNR 8 (fun i=>nearRow true (1224+i))=0 := by rfl
theorem nearPartR1232 : sumNR 8 (fun i=>nearRow true (1232+i))=0 := by rfl
theorem nearPartR1240 : sumNR 8 (fun i=>nearRow true (1240+i))=0 := by rfl
theorem nearPartR1248 : sumNR 8 (fun i=>nearRow true (1248+i))=0 := by rfl
theorem nearPartR1256 : sumNR 8 (fun i=>nearRow true (1256+i))=0 := by rfl
theorem nearPartR1264 : sumNR 8 (fun i=>nearRow true (1264+i))=0 := by rfl
theorem nearPartR1272 : sumNR 8 (fun i=>nearRow true (1272+i))=0 := by rfl
theorem nearGroupR1200 : sumNR 80 (fun i=>nearRow true (1200+i))=0 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartR1272
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartR1264
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartR1256
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartR1248
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartR1240
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartR1232
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartR1224
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartR1216
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartR1208
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartR1200]
end EHReflect.Resolution.K497
