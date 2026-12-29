import EHReflect.K91HybridRat
noncomputable section
namespace EHReflect.Resolution.K91
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def polyScale (a : List ℚ) (s : ℚ) : List ℚ := a.map (fun x=>x*s)
def polyAdd (a b : List ℚ) : List ℚ :=
  (List.range (max a.length b.length)).map (fun i=>a.getD i 0 + b.getD i 0)
def polyDer (a : List ℚ) : List ℚ :=
  (List.range (a.length-1)).map (fun (i:ℕ)=>((i:ℚ)+1)*a.getD (i+1) 0)
def polyMul (a b : List ℚ) : List ℚ :=
  (List.range (a.length+b.length-1)).map (fun k=>
    ((List.range (k+1)).map (fun i=>a.getD i 0*b.getD (k-i) 0)).sum)
def taperA : ℚ := 84/100
def taperB : ℚ := 99/100
def taperLen : ℚ := taperB-taperA
def polyH (lam : ℚ) : ℕ→List ℚ
| 0 => [0,0,0,10,-15,6]
| j+1 => polyAdd (polyScale (polyDer (polyH lam j)) (1/taperLen)) (polyScale (polyH lam j) (-lam))
def epA (p : List ℚ) (q : ℚ) : ℚ :=
  ((List.range p.length).map (fun k=>p.getD k 0*(k.factorial:ℚ)/q^(k+1))).sum
def epB (p : List ℚ) (q : ℚ) : ℚ :=
  ((List.range p.length).map (fun k=>p.getD k 0*(k.factorial:ℚ)/q^(k+1)*expSum q k)).sum
def epUpper (p : List ℚ) (q : ℚ) : ℚ :=
  epA p q-epB p q*(if 0≤epB p q then enegLo q else enegHi q)
def Hcomponent (lam : ℚ) (j : ℕ) : ℚ :=
  let p := polyH lam j
  let I := epUpper (polyMul p p) (2*lam*taperLen)
  enegHi (2*lam*taperA)*taperLen*I+lam^(2*j)*enegHi (2*lam*taperB)/(2*lam)
theorem poly20_0 : polyH 20 0=[((0:ℚ)/1), ((0:ℚ)/1), ((0:ℚ)/1), ((10:ℚ)/1), ((-15:ℚ)/1), ((6:ℚ)/1)] := by decide +kernel
theorem sqpoly20_0 : polyMul (polyH 20 0) (polyH 20 0)=[((0:ℚ)/1), ((0:ℚ)/1), ((0:ℚ)/1), ((0:ℚ)/1), ((0:ℚ)/1), ((0:ℚ)/1), ((100:ℚ)/1), ((-300:ℚ)/1), ((345:ℚ)/1), ((-180:ℚ)/1), ((36:ℚ)/1)] := by
  rw [poly20_0]
  decide +kernel
theorem epA20_0 : epA (polyMul (polyH 20 0) (polyH 20 0)) ((6:ℚ)/1)=((25:ℚ)/1458) := by
  rw [sqpoly20_0]
  decide +kernel
theorem epB20_0 : epB (polyMul (polyH 20 0) (polyH 20 0)) ((6:ℚ)/1)=((3179:ℚ)/729) := by
  rw [sqpoly20_0]
  decide +kernel
theorem H20_0 : Hcomponent 20 0≤((259:ℚ)/100000000000000000000) := by
  unfold Hcomponent
  dsimp only
  have hq : 2*(20:ℚ)*taperLen=((6:ℚ)/1) := by decide +kernel
  rw [hq,epUpper,epA20_0,epB20_0]
  rw [if_pos (by decide +kernel : 0≤((3179:ℚ)/729))]
  decide +kernel
theorem poly20_1 : polyH 20 1=[((0:ℚ)/1), ((0:ℚ)/1), ((200:ℚ)/1), ((-600:ℚ)/1), ((500:ℚ)/1), ((-120:ℚ)/1)] := by decide +kernel
theorem sqpoly20_1 : polyMul (polyH 20 1) (polyH 20 1)=[((0:ℚ)/1), ((0:ℚ)/1), ((0:ℚ)/1), ((0:ℚ)/1), ((40000:ℚ)/1), ((-240000:ℚ)/1), ((560000:ℚ)/1), ((-648000:ℚ)/1), ((394000:ℚ)/1), ((-120000:ℚ)/1), ((14400:ℚ)/1)] := by
  rw [poly20_1]
  decide +kernel
theorem epA20_1 : epA (polyMul (polyH 20 1) (polyH 20 1)) ((6:ℚ)/1)=((5000:ℚ)/2187) := by
  rw [sqpoly20_1]
  decide +kernel
theorem epB20_1 : epB (polyMul (polyH 20 1) (polyH 20 1)) ((6:ℚ)/1)=((396800:ℚ)/2187) := by
  rw [sqpoly20_1]
  decide +kernel
theorem H20_1 : Hcomponent 20 1≤((3:ℚ)/3906250000000000) := by
  unfold Hcomponent
  dsimp only
  have hq : 2*(20:ℚ)*taperLen=((6:ℚ)/1) := by decide +kernel
  rw [hq,epUpper,epA20_1,epB20_1]
  rw [if_pos (by decide +kernel : 0≤((396800:ℚ)/2187))]
  decide +kernel
theorem poly20_2 : polyH 20 2=[((0:ℚ)/1), ((8000:ℚ)/3), ((-16000:ℚ)/1), ((76000:ℚ)/3), ((-14000:ℚ)/1), ((2400:ℚ)/1)] := by decide +kernel
theorem sqpoly20_2 : polyMul (polyH 20 2) (polyH 20 2)=[((0:ℚ)/1), ((0:ℚ)/1), ((64000000:ℚ)/9), ((-256000000:ℚ)/3), ((3520000000:ℚ)/9), ((-2656000000:ℚ)/3), ((9923200000:ℚ)/9), ((-2358400000:ℚ)/3), ((317600000:ℚ)/1), ((-67200000:ℚ)/1), ((5760000:ℚ)/1)] := by
  rw [poly20_2]
  decide +kernel
theorem epA20_2 : epA (polyMul (polyH 20 2) (polyH 20 2)) ((6:ℚ)/1)=((2000000:ℚ)/729) := by
  rw [sqpoly20_2]
  decide +kernel
theorem epB20_2 : epB (polyMul (polyH 20 2) (polyH 20 2)) ((6:ℚ)/1)=((76640000:ℚ)/729) := by
  rw [sqpoly20_2]
  decide +kernel
theorem H20_2 : Hcomponent 20 2≤((9777:ℚ)/10000000000000000) := by
  unfold Hcomponent
  dsimp only
  have hq : 2*(20:ℚ)*taperLen=((6:ℚ)/1) := by decide +kernel
  rw [hq,epUpper,epA20_2,epB20_2]
  rw [if_pos (by decide +kernel : 0≤((76640000:ℚ)/729))]
  decide +kernel
theorem poly20_3 : polyH 20 3=[((160000:ℚ)/9), ((-800000:ℚ)/3), ((2480000:ℚ)/3), ((-880000:ℚ)/1), ((360000:ℚ)/1), ((-48000:ℚ)/1)] := by decide +kernel
theorem sqpoly20_3 : polyMul (polyH 20 3) (polyH 20 3)=[((25600000000:ℚ)/81), ((-256000000000:ℚ)/27), ((2713600000000:ℚ)/27), ((-4249600000000:ℚ)/9), ((10489600000000:ℚ)/9), ((-1648640000000:ℚ)/1), ((1395200000000:ℚ)/1), ((-712960000000:ℚ)/1), ((214080000000:ℚ)/1), ((-34560000000:ℚ)/1), ((2304000000:ℚ)/1)] := by
  rw [poly20_3]
  decide +kernel
theorem epA20_3 : epA (polyMul (polyH 20 3) (polyH 20 3)) ((6:ℚ)/1)=((8800000000:ℚ)/729) := by
  rw [sqpoly20_3]
  decide +kernel
theorem epB20_3 : epB (polyMul (polyH 20 3) (polyH 20 3)) ((6:ℚ)/1)=((23296000000:ℚ)/729) := by
  rw [sqpoly20_3]
  decide +kernel
theorem H20_3 : Hcomponent 20 3≤((461:ℚ)/100000000000) := by
  unfold Hcomponent
  dsimp only
  have hq : 2*(20:ℚ)*taperLen=((6:ℚ)/1) := by decide +kernel
  rw [hq,epUpper,epA20_3,epB20_3]
  rw [if_pos (by decide +kernel : 0≤((23296000000:ℚ)/729))]
  decide +kernel
theorem poly40_0 : polyH 40 0=[((0:ℚ)/1), ((0:ℚ)/1), ((0:ℚ)/1), ((10:ℚ)/1), ((-15:ℚ)/1), ((6:ℚ)/1)] := by decide +kernel
theorem sqpoly40_0 : polyMul (polyH 40 0) (polyH 40 0)=[((0:ℚ)/1), ((0:ℚ)/1), ((0:ℚ)/1), ((0:ℚ)/1), ((0:ℚ)/1), ((0:ℚ)/1), ((100:ℚ)/1), ((-300:ℚ)/1), ((345:ℚ)/1), ((-180:ℚ)/1), ((36:ℚ)/1)] := by
  rw [poly40_0]
  decide +kernel
theorem epA40_0 : epA (polyMul (polyH 40 0) (polyH 40 0)) ((12:ℚ)/1)=((925:ℚ)/2985984) := by
  rw [sqpoly40_0]
  decide +kernel
theorem epB40_0 : epB (polyMul (polyH 40 0) (polyH 40 0)) ((12:ℚ)/1)=((304417:ℚ)/2985984) := by
  rw [sqpoly40_0]
  decide +kernel
theorem H40_0 : Hcomponent 40 0≤((19:ℚ)/62500000000000000000000000000000000) := by
  unfold Hcomponent
  dsimp only
  have hq : 2*(40:ℚ)*taperLen=((12:ℚ)/1) := by decide +kernel
  rw [hq,epUpper,epA40_0,epB40_0]
  rw [if_pos (by decide +kernel : 0≤((304417:ℚ)/2985984))]
  decide +kernel
theorem poly40_1 : polyH 40 1=[((0:ℚ)/1), ((0:ℚ)/1), ((200:ℚ)/1), ((-800:ℚ)/1), ((800:ℚ)/1), ((-240:ℚ)/1)] := by decide +kernel
theorem sqpoly40_1 : polyMul (polyH 40 1) (polyH 40 1)=[((0:ℚ)/1), ((0:ℚ)/1), ((0:ℚ)/1), ((0:ℚ)/1), ((40000:ℚ)/1), ((-320000:ℚ)/1), ((960000:ℚ)/1), ((-1376000:ℚ)/1), ((1024000:ℚ)/1), ((-384000:ℚ)/1), ((57600:ℚ)/1)] := by
  rw [poly40_1]
  decide +kernel
theorem epA40_1 : epA (polyMul (polyH 40 1) (polyH 40 1)) ((12:ℚ)/1)=((26875:ℚ)/139968) := by
  rw [sqpoly40_1]
  decide +kernel
theorem epB40_1 : epB (polyMul (polyH 40 1) (polyH 40 1)) ((12:ℚ)/1)=((16914775:ℚ)/139968) := by
  rw [sqpoly40_1]
  decide +kernel
theorem H40_1 : Hcomponent 40 1≤((471:ℚ)/2500000000000000000000000000000000) := by
  unfold Hcomponent
  dsimp only
  have hq : 2*(40:ℚ)*taperLen=((12:ℚ)/1) := by decide +kernel
  rw [hq,epUpper,epA40_1,epB40_1]
  rw [if_pos (by decide +kernel : 0≤((16914775:ℚ)/139968))]
  decide +kernel
theorem poly40_2 : polyH 40 2=[((0:ℚ)/1), ((8000:ℚ)/3), ((-24000:ℚ)/1), ((160000:ℚ)/3), ((-40000:ℚ)/1), ((9600:ℚ)/1)] := by decide +kernel
theorem sqpoly40_2 : polyMul (polyH 40 2) (polyH 40 2)=[((0:ℚ)/1), ((0:ℚ)/1), ((64000000:ℚ)/9), ((-128000000:ℚ)/1), ((7744000000:ℚ)/9), ((-8320000000:ℚ)/3), ((43340800000:ℚ)/9), ((-14182400000:ℚ)/3), ((2624000000:ℚ)/1), ((-768000000:ℚ)/1), ((92160000:ℚ)/1)] := by
  rw [poly40_2]
  decide +kernel
theorem epA40_2 : epA (polyMul (polyH 40 2) (polyH 40 2)) ((12:ℚ)/1)=((390625:ℚ)/729) := by
  rw [sqpoly40_2]
  decide +kernel
theorem epB40_2 : epB (polyMul (polyH 40 2) (polyH 40 2)) ((12:ℚ)/1)=((174323125:ℚ)/729) := by
  rw [sqpoly40_2]
  decide +kernel
theorem H40_2 : Hcomponent 40 2≤((2627:ℚ)/5000000000000000000000000000000) := by
  unfold Hcomponent
  dsimp only
  have hq : 2*(40:ℚ)*taperLen=((12:ℚ)/1) := by decide +kernel
  rw [hq,epUpper,epA40_2,epB40_2]
  rw [if_pos (by decide +kernel : 0≤((174323125:ℚ)/729))]
  decide +kernel
theorem poly40_3 : polyH 40 3=[((160000:ℚ)/9), ((-1280000:ℚ)/3), ((6080000:ℚ)/3), ((-3200000:ℚ)/1), ((1920000:ℚ)/1), ((-384000:ℚ)/1)] := by decide +kernel
theorem sqpoly40_3 : polyMul (polyH 40 3) (polyH 40 3)=[((25600000000:ℚ)/81), ((-409600000000:ℚ)/27), ((6860800000000:ℚ)/27), ((-1843200000000:ℚ)/1), ((62156800000000:ℚ)/9), ((-14622720000000:ℚ)/1), ((18350080000000:ℚ)/1), ((-13844480000000:ℚ)/1), ((6144000000000:ℚ)/1), ((-1474560000000:ℚ)/1), ((147456000000:ℚ)/1)] := by
  rw [poly40_3]
  decide +kernel
theorem epA40_3 : epA (polyMul (polyH 40 3) (polyH 40 3)) ((12:ℚ)/1)=((4925000000:ℚ)/729) := by
  rw [sqpoly40_3]
  decide +kernel
theorem epB40_3 : epB (polyMul (polyH 40 3) (polyH 40 3)) ((12:ℚ)/1)=((229697000000:ℚ)/729) := by
  rw [sqpoly40_3]
  decide +kernel
theorem H40_3 : Hcomponent 40 3≤((3313:ℚ)/500000000000000000000000000) := by
  unfold Hcomponent
  dsimp only
  have hq : 2*(40:ℚ)*taperLen=((12:ℚ)/1) := by decide +kernel
  rw [hq,epUpper,epA40_3,epB40_3]
  rw [if_pos (by decide +kernel : 0≤((229697000000:ℚ)/729))]
  decide +kernel
#print axioms H20_3
#print axioms H40_3
end EHReflect.Resolution.K91
