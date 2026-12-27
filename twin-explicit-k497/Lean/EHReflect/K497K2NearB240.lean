import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartB240 : sumNR 8 (fun i=>nearRow false (240+i))=0 := by rfl
theorem nearPartB248 : sumNR 8 (fun i=>nearRow false (248+i))=0 := by rfl
theorem nearPartB256 : sumNR 8 (fun i=>nearRow false (256+i))=0 := by rfl
theorem nearPartB264 : sumNR 8 (fun i=>nearRow false (264+i))=0 := by rfl
theorem nearPartB272 : sumNR 8 (fun i=>nearRow false (272+i))=0 := by rfl
theorem nearPartB280 : sumNR 8 (fun i=>nearRow false (280+i))=0 := by rfl
theorem nearPartB288 : sumNR 8 (fun i=>nearRow false (288+i))=0 := by rfl
theorem nearPartB296 : sumNR 8 (fun i=>nearRow false (296+i))=943172482502258108 := by rfl
theorem nearPartB304 : sumNR 8 (fun i=>nearRow false (304+i))=2613833486120453372 := by rfl
theorem nearPartB312 : sumNR 8 (fun i=>nearRow false (312+i))=359270202536505462672 := by rfl
theorem nearGroupB240 : sumNR 80 (fun i=>nearRow false (240+i))=362827208505128174152 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartB312
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartB304
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartB296
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartB288
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartB280
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartB272
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartB264
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartB256
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartB248
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartB240]
end EHReflect.Resolution.K497
