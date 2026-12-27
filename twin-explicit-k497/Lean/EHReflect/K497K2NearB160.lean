import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartB160 : sumNR 8 (fun i=>nearRow false (160+i))=0 := by rfl
theorem nearPartB168 : sumNR 8 (fun i=>nearRow false (168+i))=0 := by rfl
theorem nearPartB176 : sumNR 8 (fun i=>nearRow false (176+i))=0 := by rfl
theorem nearPartB184 : sumNR 8 (fun i=>nearRow false (184+i))=0 := by rfl
theorem nearPartB192 : sumNR 8 (fun i=>nearRow false (192+i))=0 := by rfl
theorem nearPartB200 : sumNR 8 (fun i=>nearRow false (200+i))=0 := by rfl
theorem nearPartB208 : sumNR 8 (fun i=>nearRow false (208+i))=0 := by rfl
theorem nearPartB216 : sumNR 8 (fun i=>nearRow false (216+i))=0 := by rfl
theorem nearPartB224 : sumNR 8 (fun i=>nearRow false (224+i))=0 := by rfl
theorem nearPartB232 : sumNR 8 (fun i=>nearRow false (232+i))=0 := by rfl
theorem nearGroupB160 : sumNR 80 (fun i=>nearRow false (160+i))=0 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartB232
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartB224
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartB216
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartB208
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartB200
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartB192
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartB184
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartB176
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartB168
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartB160]
end EHReflect.Resolution.K497
