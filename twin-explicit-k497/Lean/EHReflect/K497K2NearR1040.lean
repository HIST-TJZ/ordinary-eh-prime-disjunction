import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartR1040 : sumNR 8 (fun i=>nearRow true (1040+i))=35893694834487583842834 := by rfl
theorem nearPartR1048 : sumNR 8 (fun i=>nearRow true (1048+i))=58269522115126258008879 := by rfl
theorem nearPartR1056 : sumNR 8 (fun i=>nearRow true (1056+i))=63310871655429779011856 := by rfl
theorem nearPartR1064 : sumNR 8 (fun i=>nearRow true (1064+i))=42765544033340640407384 := by rfl
theorem nearPartR1072 : sumNR 8 (fun i=>nearRow true (1072+i))=10457732664218843601320 := by rfl
theorem nearPartR1080 : sumNR 8 (fun i=>nearRow true (1080+i))=330754746442945467282 := by rfl
theorem nearPartR1088 : sumNR 8 (fun i=>nearRow true (1088+i))=1237916745021271088 := by rfl
theorem nearPartR1096 : sumNR 8 (fun i=>nearRow true (1096+i))=539920418952333112 := by rfl
theorem nearPartR1104 : sumNR 8 (fun i=>nearRow true (1104+i))=0 := by rfl
theorem nearPartR1112 : sumNR 8 (fun i=>nearRow true (1112+i))=0 := by rfl
theorem nearGroupR1040 : sumNR 80 (fun i=>nearRow true (1040+i))=211029897886210023943755 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartR1112
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartR1104
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartR1096
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartR1088
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartR1080
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartR1072
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartR1064
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartR1056
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartR1048
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartR1040]
end EHReflect.Resolution.K497
