import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartR160 : sumNR 8 (fun i=>nearRow true (160+i))=0 := by rfl
theorem nearPartR168 : sumNR 8 (fun i=>nearRow true (168+i))=0 := by rfl
theorem nearPartR176 : sumNR 8 (fun i=>nearRow true (176+i))=0 := by rfl
theorem nearPartR184 : sumNR 8 (fun i=>nearRow true (184+i))=0 := by rfl
theorem nearPartR192 : sumNR 8 (fun i=>nearRow true (192+i))=0 := by rfl
theorem nearPartR200 : sumNR 8 (fun i=>nearRow true (200+i))=0 := by rfl
theorem nearPartR208 : sumNR 8 (fun i=>nearRow true (208+i))=0 := by rfl
theorem nearPartR216 : sumNR 8 (fun i=>nearRow true (216+i))=0 := by rfl
theorem nearPartR224 : sumNR 8 (fun i=>nearRow true (224+i))=0 := by rfl
theorem nearPartR232 : sumNR 8 (fun i=>nearRow true (232+i))=0 := by rfl
theorem nearGroupR160 : sumNR 80 (fun i=>nearRow true (160+i))=0 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartR232
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartR224
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartR216
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartR208
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartR200
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartR192
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartR184
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartR176
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartR168
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartR160]
end EHReflect.Resolution.K497
