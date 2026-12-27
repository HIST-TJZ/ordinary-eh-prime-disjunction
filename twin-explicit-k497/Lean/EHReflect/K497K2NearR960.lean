import EHReflect.K497K2Blocks
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nearPartR960 : sumNR 8 (fun i=>nearRow true (960+i))=26163119240917449113072 := by rfl
theorem nearPartR968 : sumNR 8 (fun i=>nearRow true (968+i))=19574397966153994196600 := by rfl
theorem nearPartR976 : sumNR 8 (fun i=>nearRow true (976+i))=14518443514934437245012 := by rfl
theorem nearPartR984 : sumNR 8 (fun i=>nearRow true (984+i))=11155060769039087052324 := by rfl
theorem nearPartR992 : sumNR 8 (fun i=>nearRow true (992+i))=8845317122678578498153 := by rfl
theorem nearPartR1000 : sumNR 8 (fun i=>nearRow true (1000+i))=6821803240772852301006 := by rfl
theorem nearPartR1008 : sumNR 8 (fun i=>nearRow true (1008+i))=4650904703440044833790 := by rfl
theorem nearPartR1016 : sumNR 8 (fun i=>nearRow true (1016+i))=2027433847754211888972 := by rfl
theorem nearPartR1024 : sumNR 8 (fun i=>nearRow true (1024+i))=2838996352548104434092 := by rfl
theorem nearPartR1032 : sumNR 8 (fun i=>nearRow true (1032+i))=14290996541725598678199 := by rfl
theorem nearGroupR960 : sumNR 80 (fun i=>nearRow true (960+i))=110886473299964358241220 := by
  rw [show 80=72+8 by rfl,sumNR_append]
  have h72 := nearPartR1032
  simp only [← Nat.add_assoc] at *
  rw [h72]
  rw [show 72=64+8 by rfl,sumNR_append]
  have h64 := nearPartR1024
  simp only [← Nat.add_assoc] at *
  rw [h64]
  rw [show 64=56+8 by rfl,sumNR_append]
  have h56 := nearPartR1016
  simp only [← Nat.add_assoc] at *
  rw [h56]
  rw [show 56=48+8 by rfl,sumNR_append]
  have h48 := nearPartR1008
  simp only [← Nat.add_assoc] at *
  rw [h48]
  rw [show 48=40+8 by rfl,sumNR_append]
  have h40 := nearPartR1000
  simp only [← Nat.add_assoc] at *
  rw [h40]
  rw [show 40=32+8 by rfl,sumNR_append]
  have h32 := nearPartR992
  simp only [← Nat.add_assoc] at *
  rw [h32]
  rw [show 32=24+8 by rfl,sumNR_append]
  have h24 := nearPartR984
  simp only [← Nat.add_assoc] at *
  rw [h24]
  rw [show 24=16+8 by rfl,sumNR_append]
  have h16 := nearPartR976
  simp only [← Nat.add_assoc] at *
  rw [h16]
  rw [show 16=8+8 by rfl,sumNR_append]
  have h8 := nearPartR968
  simp only [← Nat.add_assoc] at *
  rw [h8]
  rw [nearPartR960]
end EHReflect.Resolution.K497
