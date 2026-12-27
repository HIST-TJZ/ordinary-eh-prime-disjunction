import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartR640 : sumNR 8 (fun i=>nearRow true (640+i))=34350191564938895627158 := by rfl
theorem nearPartR648 : sumNR 8 (fun i=>nearRow true (648+i))=34888465786122309267190 := by rfl
theorem nearPartR656 : sumNR 8 (fun i=>nearRow true (656+i))=28332955239195566898092 := by rfl
theorem nearPartR664 : sumNR 8 (fun i=>nearRow true (664+i))=13729613243186107484403 := by rfl
theorem nearPartR672 : sumNR 8 (fun i=>nearRow true (672+i))=2531119518891464112435 := by rfl
theorem nearPartR680 : sumNR 8 (fun i=>nearRow true (680+i))=64126875897256204044 := by rfl
theorem nearPartR688 : sumNR 8 (fun i=>nearRow true (688+i))=1233466196829928448 := by rfl
theorem nearPartR696 : sumNR 8 (fun i=>nearRow true (696+i))=539920418952333112 := by rfl
theorem nearPartR704 : sumNR 8 (fun i=>nearRow true (704+i))=0 := by rfl
theorem nearPartR712 : sumNR 8 (fun i=>nearRow true (712+i))=0 := by rfl
theorem nearGroupR640 : sumNR 80 (fun i=>nearRow true (640+i))=113898245614847381854882 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartR712
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartR704
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartR696
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartR688
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartR680
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartR672
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartR664
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartR656
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartR648
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartR640]
end EHReflect.Resolution.K497
