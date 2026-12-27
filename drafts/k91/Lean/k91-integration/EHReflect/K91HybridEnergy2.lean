import EHReflect.K91ExpBounds
noncomputable section
namespace EHReflect.Resolution.K91
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def epUpper2 (p : List ℚ) (q : ℚ) : ℚ :=
  epA p q-epB p q*(if 0≤epB p q then enegLo2 q else enegHi q)
def Hcomponent2 (lam : ℚ) (j : ℕ) : ℚ :=
  let p := polyH lam j
  let I := epUpper2 (polyMul p p) (2*lam*taperLen)
  enegHi (2*lam*taperA)*taperLen*I+lam^(2*j)*enegHi (2*lam*taperB)/(2*lam)
theorem expPos02_2 : 1/enegLo2 (1/50)≤10203/10000 := by decide +kernel
theorem expPos04_2 : 1/enegLo2 (1/25)≤10409/10000 := by decide +kernel
theorem expNeg80 : enegHi 80≤2/10^35 := by decide +kernel
theorem H20_0_2 : Hcomponent2 20 0≤((259:ℚ)/100000000000000000000) := by
  unfold Hcomponent2
  dsimp only
  have hq : 2*(20:ℚ)*taperLen=((6:ℚ)/1) := by decide +kernel
  rw [hq,epUpper2,epA20_0,epB20_0]
  rw [if_pos (by decide +kernel : 0≤((3179:ℚ)/729))]
  decide +kernel
theorem H20_1_2 : Hcomponent2 20 1≤((3:ℚ)/3906250000000000) := by
  unfold Hcomponent2
  dsimp only
  have hq : 2*(20:ℚ)*taperLen=((6:ℚ)/1) := by decide +kernel
  rw [hq,epUpper2,epA20_1,epB20_1]
  rw [if_pos (by decide +kernel : 0≤((396800:ℚ)/2187))]
  decide +kernel
theorem H20_2_2 : Hcomponent2 20 2≤((9777:ℚ)/10000000000000000) := by
  unfold Hcomponent2
  dsimp only
  have hq : 2*(20:ℚ)*taperLen=((6:ℚ)/1) := by decide +kernel
  rw [hq,epUpper2,epA20_2,epB20_2]
  rw [if_pos (by decide +kernel : 0≤((76640000:ℚ)/729))]
  decide +kernel
theorem H20_3_2 : Hcomponent2 20 3≤((461:ℚ)/100000000000) := by
  unfold Hcomponent2
  dsimp only
  have hq : 2*(20:ℚ)*taperLen=((6:ℚ)/1) := by decide +kernel
  rw [hq,epUpper2,epA20_3,epB20_3]
  rw [if_pos (by decide +kernel : 0≤((23296000000:ℚ)/729))]
  decide +kernel
theorem H40_0_2 : Hcomponent2 40 0≤((19:ℚ)/62500000000000000000000000000000000) := by
  unfold Hcomponent2
  dsimp only
  have hq : 2*(40:ℚ)*taperLen=((12:ℚ)/1) := by decide +kernel
  rw [hq,epUpper2,epA40_0,epB40_0]
  rw [if_pos (by decide +kernel : 0≤((304417:ℚ)/2985984))]
  decide +kernel
theorem H40_1_2 : Hcomponent2 40 1≤((471:ℚ)/2500000000000000000000000000000000) := by
  unfold Hcomponent2
  dsimp only
  have hq : 2*(40:ℚ)*taperLen=((12:ℚ)/1) := by decide +kernel
  rw [hq,epUpper2,epA40_1,epB40_1]
  rw [if_pos (by decide +kernel : 0≤((16914775:ℚ)/139968))]
  decide +kernel
theorem H40_2_2 : Hcomponent2 40 2≤((2627:ℚ)/5000000000000000000000000000000) := by
  unfold Hcomponent2
  dsimp only
  have hq : 2*(40:ℚ)*taperLen=((12:ℚ)/1) := by decide +kernel
  rw [hq,epUpper2,epA40_2,epB40_2]
  rw [if_pos (by decide +kernel : 0≤((174323125:ℚ)/729))]
  decide +kernel
theorem H40_3_2 : Hcomponent2 40 3≤((3313:ℚ)/500000000000000000000000000) := by
  unfold Hcomponent2
  dsimp only
  have hq : 2*(40:ℚ)*taperLen=((12:ℚ)/1) := by decide +kernel
  rw [hq,epUpper2,epA40_3,epB40_3]
  rw [if_pos (by decide +kernel : 0≤((229697000000:ℚ)/729))]
  decide +kernel
#print axioms H20_3_2
#print axioms H40_3_2
end EHReflect.Resolution.K91
