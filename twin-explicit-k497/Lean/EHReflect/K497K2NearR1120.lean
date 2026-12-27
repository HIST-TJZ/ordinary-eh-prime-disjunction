import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartR1120 : sumNR 8 (fun i=>nearRow true (1120+i))=0 := by rfl
theorem nearPartR1128 : sumNR 8 (fun i=>nearRow true (1128+i))=0 := by rfl
theorem nearPartR1136 : sumNR 8 (fun i=>nearRow true (1136+i))=0 := by rfl
theorem nearPartR1144 : sumNR 8 (fun i=>nearRow true (1144+i))=0 := by rfl
theorem nearPartR1152 : sumNR 8 (fun i=>nearRow true (1152+i))=0 := by rfl
theorem nearPartR1160 : sumNR 8 (fun i=>nearRow true (1160+i))=0 := by rfl
theorem nearPartR1168 : sumNR 8 (fun i=>nearRow true (1168+i))=0 := by rfl
theorem nearPartR1176 : sumNR 8 (fun i=>nearRow true (1176+i))=0 := by rfl
theorem nearPartR1184 : sumNR 8 (fun i=>nearRow true (1184+i))=0 := by rfl
theorem nearPartR1192 : sumNR 8 (fun i=>nearRow true (1192+i))=0 := by rfl
theorem nearGroupR1120 : sumNR 80 (fun i=>nearRow true (1120+i))=0 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartR1192
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartR1184
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartR1176
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartR1168
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartR1160
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartR1152
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartR1144
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartR1136
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartR1128
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartR1120]
end EHReflect.Resolution.K497
