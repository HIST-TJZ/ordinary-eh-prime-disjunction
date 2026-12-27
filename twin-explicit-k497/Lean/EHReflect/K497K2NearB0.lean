import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartB0 : sumNR 8 (fun i=>nearRow false (0+i))=9839436258121293782411 := by rfl
theorem nearPartB8 : sumNR 8 (fun i=>nearRow false (8+i))=12518124630654581446804 := by rfl
theorem nearPartB16 : sumNR 8 (fun i=>nearRow false (16+i))=16539767485330097225124 := by rfl
theorem nearPartB24 : sumNR 8 (fun i=>nearRow false (24+i))=22340420241432265748328 := by rfl
theorem nearPartB32 : sumNR 8 (fun i=>nearRow false (32+i))=29206589991797278060392 := by rfl
theorem nearPartB40 : sumNR 8 (fun i=>nearRow false (40+i))=34350191564938895627158 := by rfl
theorem nearPartB48 : sumNR 8 (fun i=>nearRow false (48+i))=34888465786122309267190 := by rfl
theorem nearPartB56 : sumNR 8 (fun i=>nearRow false (56+i))=28332955239195566898092 := by rfl
theorem nearPartB64 : sumNR 8 (fun i=>nearRow false (64+i))=13729613243186107484403 := by rfl
theorem nearPartB72 : sumNR 8 (fun i=>nearRow false (72+i))=2531119518891464112435 := by rfl
theorem nearGroupB0 : sumNR 80 (fun i=>nearRow false (0+i))=204276683959669859652337 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartB72
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartB64
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartB56
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartB48
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartB40
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartB32
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartB24
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartB16
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartB8
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartB0]
end EHReflect.Resolution.K497
