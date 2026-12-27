import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartR880 : sumNR 8 (fun i=>nearRow true (880+i))=0 := by rfl
theorem nearPartR888 : sumNR 8 (fun i=>nearRow true (888+i))=0 := by rfl
theorem nearPartR896 : sumNR 8 (fun i=>nearRow true (896+i))=943172482502258108 := by rfl
theorem nearPartR904 : sumNR 8 (fun i=>nearRow true (904+i))=2613833486120453372 := by rfl
theorem nearPartR912 : sumNR 8 (fun i=>nearRow true (912+i))=359270202536505462672 := by rfl
theorem nearPartR920 : sumNR 8 (fun i=>nearRow true (920+i))=5838579732439915110589 := by rfl
theorem nearPartR928 : sumNR 8 (fun i=>nearRow true (928+i))=20425318282423281210070 := by rfl
theorem nearPartR936 : sumNR 8 (fun i=>nearRow true (936+i))=32415317462460689717782 := by rfl
theorem nearPartR944 : sumNR 8 (fun i=>nearRow true (944+i))=35298896101881475872014 := by rfl
theorem nearPartR952 : sumNR 8 (fun i=>nearRow true (952+i))=32481192247814678923054 := by rfl
theorem nearGroupR880 : sumNR 80 (fun i=>nearRow true (880+i))=126822131035525169007661 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartR952
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartR944
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartR936
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartR928
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartR920
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartR912
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartR904
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartR896
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartR888
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartR880]
end EHReflect.Resolution.K497
