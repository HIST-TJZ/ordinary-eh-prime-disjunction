import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartR800 : sumNR 8 (fun i=>nearRow true (800+i))=0 := by rfl
theorem nearPartR808 : sumNR 8 (fun i=>nearRow true (808+i))=0 := by rfl
theorem nearPartR816 : sumNR 8 (fun i=>nearRow true (816+i))=0 := by rfl
theorem nearPartR824 : sumNR 8 (fun i=>nearRow true (824+i))=0 := by rfl
theorem nearPartR832 : sumNR 8 (fun i=>nearRow true (832+i))=0 := by rfl
theorem nearPartR840 : sumNR 8 (fun i=>nearRow true (840+i))=0 := by rfl
theorem nearPartR848 : sumNR 8 (fun i=>nearRow true (848+i))=0 := by rfl
theorem nearPartR856 : sumNR 8 (fun i=>nearRow true (856+i))=0 := by rfl
theorem nearPartR864 : sumNR 8 (fun i=>nearRow true (864+i))=0 := by rfl
theorem nearPartR872 : sumNR 8 (fun i=>nearRow true (872+i))=0 := by rfl
theorem nearGroupR800 : sumNR 80 (fun i=>nearRow true (800+i))=0 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartR872
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartR864
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartR856
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartR848
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartR840
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartR832
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartR824
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartR816
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartR808
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartR800]
end EHReflect.Resolution.K497
