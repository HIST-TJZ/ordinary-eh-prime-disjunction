import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartR0 : sumNR 8 (fun i=>nearRow true (0+i))=0 := by rfl
theorem nearPartR8 : sumNR 8 (fun i=>nearRow true (8+i))=0 := by rfl
theorem nearPartR16 : sumNR 8 (fun i=>nearRow true (16+i))=0 := by rfl
theorem nearPartR24 : sumNR 8 (fun i=>nearRow true (24+i))=0 := by rfl
theorem nearPartR32 : sumNR 8 (fun i=>nearRow true (32+i))=0 := by rfl
theorem nearPartR40 : sumNR 8 (fun i=>nearRow true (40+i))=0 := by rfl
theorem nearPartR48 : sumNR 8 (fun i=>nearRow true (48+i))=0 := by rfl
theorem nearPartR56 : sumNR 8 (fun i=>nearRow true (56+i))=0 := by rfl
theorem nearPartR64 : sumNR 8 (fun i=>nearRow true (64+i))=0 := by rfl
theorem nearPartR72 : sumNR 8 (fun i=>nearRow true (72+i))=0 := by rfl
theorem nearGroupR0 : sumNR 80 (fun i=>nearRow true (0+i))=0 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartR72
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartR64
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartR56
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartR48
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartR40
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartR32
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartR24
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartR16
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartR8
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartR0]
end EHReflect.Resolution.K497
