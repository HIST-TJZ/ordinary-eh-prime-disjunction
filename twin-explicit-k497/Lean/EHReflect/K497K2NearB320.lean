import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartB320 : sumNR 8 (fun i=>nearRow false (320+i))=5838579732439915110589 := by rfl
theorem nearPartB328 : sumNR 8 (fun i=>nearRow false (328+i))=20425318282423281210070 := by rfl
theorem nearPartB336 : sumNR 8 (fun i=>nearRow false (336+i))=32415317462460689717782 := by rfl
theorem nearPartB344 : sumNR 8 (fun i=>nearRow false (344+i))=35298896101881475872014 := by rfl
theorem nearPartB352 : sumNR 8 (fun i=>nearRow false (352+i))=32481192247814678923054 := by rfl
theorem nearPartB360 : sumNR 8 (fun i=>nearRow false (360+i))=26163119240917449113072 := by rfl
theorem nearPartB368 : sumNR 8 (fun i=>nearRow false (368+i))=19574397966153994196600 := by rfl
theorem nearPartB376 : sumNR 8 (fun i=>nearRow false (376+i))=14518443514934437245012 := by rfl
theorem nearPartB384 : sumNR 8 (fun i=>nearRow false (384+i))=11155060769039087052324 := by rfl
theorem nearPartB392 : sumNR 8 (fun i=>nearRow false (392+i))=6596190515550147363965 := by rfl
theorem nearGroupB320 : sumNR 80 (fun i=>nearRow false (320+i))=204466515833615155804482 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartB392
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartB384
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartB376
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartB368
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartB360
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartB352
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartB344
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartB336
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartB328
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartB320]
end EHReflect.Resolution.K497
