import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartR720 : sumNR 8 (fun i=>nearRow true (720+i))=0 := by rfl
theorem nearPartR728 : sumNR 8 (fun i=>nearRow true (728+i))=0 := by rfl
theorem nearPartR736 : sumNR 8 (fun i=>nearRow true (736+i))=0 := by rfl
theorem nearPartR744 : sumNR 8 (fun i=>nearRow true (744+i))=0 := by rfl
theorem nearPartR752 : sumNR 8 (fun i=>nearRow true (752+i))=0 := by rfl
theorem nearPartR760 : sumNR 8 (fun i=>nearRow true (760+i))=0 := by rfl
theorem nearPartR768 : sumNR 8 (fun i=>nearRow true (768+i))=0 := by rfl
theorem nearPartR776 : sumNR 8 (fun i=>nearRow true (776+i))=0 := by rfl
theorem nearPartR784 : sumNR 8 (fun i=>nearRow true (784+i))=0 := by rfl
theorem nearPartR792 : sumNR 8 (fun i=>nearRow true (792+i))=0 := by rfl
theorem nearGroupR720 : sumNR 80 (fun i=>nearRow true (720+i))=0 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartR792
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartR784
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartR776
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartR768
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartR760
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartR752
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartR744
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartR736
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartR728
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartR720]
end EHReflect.Resolution.K497
