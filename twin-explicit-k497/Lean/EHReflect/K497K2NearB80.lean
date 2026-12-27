import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartB80 : sumNR 8 (fun i=>nearRow false (80+i))=64126875897256204044 := by rfl
theorem nearPartB88 : sumNR 8 (fun i=>nearRow false (88+i))=1233466196829928448 := by rfl
theorem nearPartB96 : sumNR 8 (fun i=>nearRow false (96+i))=539920418952333112 := by rfl
theorem nearPartB104 : sumNR 8 (fun i=>nearRow false (104+i))=0 := by rfl
theorem nearPartB112 : sumNR 8 (fun i=>nearRow false (112+i))=0 := by rfl
theorem nearPartB120 : sumNR 8 (fun i=>nearRow false (120+i))=0 := by rfl
theorem nearPartB128 : sumNR 8 (fun i=>nearRow false (128+i))=0 := by rfl
theorem nearPartB136 : sumNR 8 (fun i=>nearRow false (136+i))=0 := by rfl
theorem nearPartB144 : sumNR 8 (fun i=>nearRow false (144+i))=0 := by rfl
theorem nearPartB152 : sumNR 8 (fun i=>nearRow false (152+i))=0 := by rfl
theorem nearGroupB80 : sumNR 80 (fun i=>nearRow false (80+i))=65900262513038465604 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartB152
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartB144
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartB136
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartB128
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartB120
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartB112
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartB104
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartB96
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartB88
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartB80]
end EHReflect.Resolution.K497
