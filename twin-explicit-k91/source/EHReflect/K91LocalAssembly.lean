import EHReflect.K91SymLocalPoint
import EHReflect.K91LocalNumericHSharp
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Limit Filter Topology Finset
open DirectMark224

theorem localRow_assembly91 {R : Row Label Pair} (hp : R.Pos) {B I e : ℝ}
    (hB : 0≤B) (hI : 0≤I) (he : 0<e) (he' : e≤1/100)
    (hu : Holds R (fun w=>|(first w).sum-1|≤e))
    (hmain : (64935:ℝ)/1000≤R.eval (fun w=>Q symMixed91 (first w)*Q broadMixed91 (last w)))
    (hcorr : R.eval (fun w=>|Q symE91 (first w)*Q broadMixed91 (last w)|)≤1781/1000)
    (hshift : R.eval errShift91≤1/32)
    (h3 : R.eval (polyFull91 3 (8*e))≤1/32)
    (hK0 : R.eval (fun w=>primeAbs91 broadK091 (first w) (last w))≤8774/1000)
    (hsmall : R.eval (fun w=>primeSmallAbs91 localRho91 broadMixed91 (first w) (last w))≤54314/1000)
    (hH : (1/2)*R.eval focusH91≤332/1000)
    (hOdd : R.eval focusOdd91≤1/16)
    (hEven : (1/2)*R.eval focusEven91≤Real.sqrt (10492*(B+90090*I))+1/128)
    (h2 : R.eval (polyMain91 2 (4/3))≤Real.sqrt (285*(B+25*I))+1/128)
    (h4 : R.eval (polyMain91 4 (1578/100))≤Real.sqrt (239*(B+649*I))+1/128)
    (h2X : R.eval (polyBoundaryX91 2 (4/3))≤335/10000)
    (h2Y : R.eval (polyBoundaryY91 2 (4/3))≤154/10000)
    (h4X : R.eval (polyBoundaryX91 4 (1578/100))≤46435/100000)
    (h4Y : R.eval (polyBoundaryY91 4 (1578/100))≤8364/100000) :
    41/1000≤B+54325*I := by
  let F := fun w=>2*|Q symE91 (first w)*Q broadMixed91 (last w)|+errShift91 w+
      polyFull91 2 (4/3) w+polyFull91 4 (1578/100) w+polyFull91 3 (8*e) w+
      (1/2)*primeAbs91 broadMixed91 (first w) (last w)
  have h : R.eval (fun w=>Q symMixed91 (first w)*Q broadMixed91 (last w))≤R.eval F := by
    unfold Row.eval
    apply sum_le_sum
    intro z hz
    by_cases hw : R.w z=0
    · rw [hw,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (symLocal_abs91 _ he he' (hu z hz hw))) (hp z hz)
  have hF : R.eval F=2*R.eval (fun w=>|Q symE91 (first w)*Q broadMixed91 (last w)|)+
      R.eval errShift91+R.eval (polyFull91 2 (4/3))+R.eval (polyFull91 4 (1578/100))+
      R.eval (polyFull91 3 (8*e))+(1/2)*R.eval (fun w=>primeAbs91 broadMixed91 (first w) (last w)) := by
    have hEq : F = (2:ℝ) • (fun w=>|Q symE91 (first w)*Q broadMixed91 (last w)|)+errShift91+
        polyFull91 2 (4/3)+polyFull91 4 (1578/100)+polyFull91 3 (8*e)+
        (1/2:ℝ) • (fun w=>primeAbs91 broadMixed91 (first w) (last w)) := rfl
    rw [hEq]
    simp only [Row.add,Row.smul]
  rw [hF] at h
  have h2full := Row.mono hp (f:=polyFull91 2 (4/3)) (g:=fun w=>polyMain91 2 (4/3) w+polyBoundaryX91 2 (4/3) w+polyBoundaryY91 2 (4/3) w)
    (fun z _=>polyFull_le91 2 (by norm_num) (R.point z))
  have h4full := Row.mono hp (f:=polyFull91 4 (1578/100)) (g:=fun w=>polyMain91 4 (1578/100) w+polyBoundaryX91 4 (1578/100) w+polyBoundaryY91 4 (1578/100) w)
    (fun z _=>polyFull_le91 4 (by norm_num) (R.point z))
  have hfocus := Row.mono hp (f:=fun w=>(if (first w).length=1 then |Q broadMixed91 (last w)| else 0))
    (g:=fun w=>primeSmallAbs91 localRho91 broadMixed91 (first w) (last w)+
      primeAbs91 broadK091 (first w) (last w)+focusH91 w+focusEven91 w+focusOdd91 w)
    (fun z _=>prime_broad_le91 (R.point z))
  simp only [Row.eval,mul_add,sum_add_distrib] at h2full h4full hfocus
  change R.eval (polyFull91 2 (4/3))≤R.eval (polyMain91 2 (4/3))+R.eval (polyBoundaryX91 2 (4/3))+R.eval (polyBoundaryY91 2 (4/3)) at h2full
  change R.eval (polyFull91 4 (1578/100))≤R.eval (polyMain91 4 (1578/100))+R.eval (polyBoundaryX91 4 (1578/100))+R.eval (polyBoundaryY91 4 (1578/100)) at h4full
  change R.eval (fun w=>primeAbs91 broadMixed91 (first w) (last w))≤
      R.eval (fun w=>primeSmallAbs91 localRho91 broadMixed91 (first w) (last w))+
      R.eval (fun w=>primeAbs91 broadK091 (first w) (last w))+R.eval focusH91+R.eval focusEven91+R.eval focusOdd91 at hfocus
  apply localGate91HSharp hB hI
  linarith only [h,hmain,hcorr,hshift,h3,hK0,hsmall,hH,hOdd,hEven,h2,h4,h2X,h2Y,h4X,h4Y,h2full,h4full,hfocus]

#print axioms localRow_assembly91
end EHReflect.Arithmetic.Frozen91
