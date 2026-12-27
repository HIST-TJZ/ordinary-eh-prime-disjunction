import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartR400 : sumNR 8 (fun i=>nearRow true (400+i))=0 := by rfl
theorem nearPartR408 : sumNR 8 (fun i=>nearRow true (408+i))=0 := by rfl
theorem nearPartR416 : sumNR 8 (fun i=>nearRow true (416+i))=0 := by rfl
theorem nearPartR424 : sumNR 8 (fun i=>nearRow true (424+i))=0 := by rfl
theorem nearPartR432 : sumNR 8 (fun i=>nearRow true (432+i))=0 := by rfl
theorem nearPartR440 : sumNR 8 (fun i=>nearRow true (440+i))=0 := by rfl
theorem nearPartR448 : sumNR 8 (fun i=>nearRow true (448+i))=0 := by rfl
theorem nearPartR456 : sumNR 8 (fun i=>nearRow true (456+i))=0 := by rfl
theorem nearPartR464 : sumNR 8 (fun i=>nearRow true (464+i))=0 := by rfl
theorem nearPartR472 : sumNR 8 (fun i=>nearRow true (472+i))=0 := by rfl
theorem nearGroupR400 : sumNR 80 (fun i=>nearRow true (400+i))=0 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartR472
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartR464
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartR456
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartR448
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartR440
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartR432
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartR424
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartR416
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartR408
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartR400]
end EHReflect.Resolution.K497
