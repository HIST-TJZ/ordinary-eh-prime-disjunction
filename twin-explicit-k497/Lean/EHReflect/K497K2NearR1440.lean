import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartR1440 : sumNR 8 (fun i=>nearRow true (1440+i))=0 := by rfl
theorem nearPartR1448 : sumNR 8 (fun i=>nearRow true (1448+i))=0 := by rfl
theorem nearPartR1456 : sumNR 8 (fun i=>nearRow true (1456+i))=0 := by rfl
theorem nearPartR1464 : sumNR 8 (fun i=>nearRow true (1464+i))=0 := by rfl
theorem nearPartR1472 : sumNR 8 (fun i=>nearRow true (1472+i))=0 := by rfl
theorem nearPartR1480 : sumNR 8 (fun i=>nearRow true (1480+i))=0 := by rfl
theorem nearPartR1488 : sumNR 8 (fun i=>nearRow true (1488+i))=0 := by rfl
theorem nearPartR1496 : sumNR 8 (fun i=>nearRow true (1496+i))=0 := by rfl
theorem nearPartR1504 : sumNR 8 (fun i=>nearRow true (1504+i))=0 := by rfl
theorem nearPartR1512 : sumNR 8 (fun i=>nearRow true (1512+i))=0 := by rfl
theorem nearGroupR1440 : sumNR 80 (fun i=>nearRow true (1440+i))=0 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartR1512
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartR1504
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartR1496
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartR1488
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartR1480
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartR1472
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartR1464
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartR1456
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartR1448
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartR1440]
end EHReflect.Resolution.K497
