import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartR480 : sumNR 8 (fun i=>nearRow true (480+i))=0 := by rfl
theorem nearPartR488 : sumNR 8 (fun i=>nearRow true (488+i))=0 := by rfl
theorem nearPartR496 : sumNR 8 (fun i=>nearRow true (496+i))=943172482502258108 := by rfl
theorem nearPartR504 : sumNR 8 (fun i=>nearRow true (504+i))=7799377176813183258 := by rfl
theorem nearPartR512 : sumNR 8 (fun i=>nearRow true (512+i))=1699266443109289511150 := by rfl
theorem nearPartR520 : sumNR 8 (fun i=>nearRow true (520+i))=21566355344452386027650 := by rfl
theorem nearPartR528 : sumNR 8 (fun i=>nearRow true (528+i))=55193236269288650636736 := by rfl
theorem nearPartR536 : sumNR 8 (fun i=>nearRow true (536+i))=63719708833256968922923 := by rfl
theorem nearPartR544 : sumNR 8 (fun i=>nearRow true (544+i))=49560396597822526732144 := by rfl
theorem nearPartR552 : sumNR 8 (fun i=>nearRow true (552+i))=25704039165515065391142 := by rfl
theorem nearGroupR480 : sumNR 80 (fun i=>nearRow true (480+i))=217451745203104202663111 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartR552
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartR544
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartR536
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartR528
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartR520
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartR512
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartR504
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartR496
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartR488
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartR480]
end EHReflect.Resolution.K497
