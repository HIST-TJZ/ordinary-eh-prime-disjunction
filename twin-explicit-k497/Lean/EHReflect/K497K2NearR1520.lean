import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartR1520 : sumNR 8 (fun i=>nearRow true (1520+i))=0 := by rfl
theorem nearPartR1528 : sumNR 8 (fun i=>nearRow true (1528+i))=0 := by rfl
theorem nearPartR1536 : sumNR 8 (fun i=>nearRow true (1536+i))=0 := by rfl
theorem nearPartR1544 : sumNR 8 (fun i=>nearRow true (1544+i))=0 := by rfl
theorem nearPartR1552 : sumNR 8 (fun i=>nearRow true (1552+i))=0 := by rfl
theorem nearPartR1560 : sumNR 8 (fun i=>nearRow true (1560+i))=0 := by rfl
theorem nearPartR1568 : sumNR 8 (fun i=>nearRow true (1568+i))=0 := by rfl
theorem nearPartR1576 : sumNR 8 (fun i=>nearRow true (1576+i))=0 := by rfl
theorem nearPartR1584 : sumNR 8 (fun i=>nearRow true (1584+i))=0 := by rfl
theorem nearPartR1592 : sumNR 8 (fun i=>nearRow true (1592+i))=0 := by rfl
theorem nearGroupR1520 : sumNR 80 (fun i=>nearRow true (1520+i))=0 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartR1592
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartR1584
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartR1576
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartR1568
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartR1560
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartR1552
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartR1544
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartR1536
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartR1528
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartR1520]
end EHReflect.Resolution.K497
