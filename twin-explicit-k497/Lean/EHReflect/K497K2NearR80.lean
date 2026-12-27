import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartR80 : sumNR 8 (fun i=>nearRow true (80+i))=0 := by rfl
theorem nearPartR88 : sumNR 8 (fun i=>nearRow true (88+i))=0 := by rfl
theorem nearPartR96 : sumNR 8 (fun i=>nearRow true (96+i))=0 := by rfl
theorem nearPartR104 : sumNR 8 (fun i=>nearRow true (104+i))=0 := by rfl
theorem nearPartR112 : sumNR 8 (fun i=>nearRow true (112+i))=0 := by rfl
theorem nearPartR120 : sumNR 8 (fun i=>nearRow true (120+i))=0 := by rfl
theorem nearPartR128 : sumNR 8 (fun i=>nearRow true (128+i))=0 := by rfl
theorem nearPartR136 : sumNR 8 (fun i=>nearRow true (136+i))=0 := by rfl
theorem nearPartR144 : sumNR 8 (fun i=>nearRow true (144+i))=0 := by rfl
theorem nearPartR152 : sumNR 8 (fun i=>nearRow true (152+i))=0 := by rfl
theorem nearGroupR80 : sumNR 80 (fun i=>nearRow true (80+i))=0 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartR152
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartR144
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartR136
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartR128
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartR120
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartR112
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartR104
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartR96
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartR88
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartR80]
end EHReflect.Resolution.K497
