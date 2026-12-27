import EHReflect.GenericPower224
import EHReflect.MovingBoard224
import Mathlib.Analysis.SpecialFunctions.Integrals
noncomputable section
namespace EHReflect.Arithmetic.Quartic91
open Short Limit Filter Topology MeasureTheory
open scoped ContDiff Interval

def a : ℝ := 1/200
def c : ℝ := 1+a
def ell : ℝ := 1/200
def L : ℝ := c+ell
def height : ℝ := 1+4*a/3

def P0 (x : ℝ) := x^4
def P1 (x : ℝ) := 1+(4*a/3)*(1-(1-(x-1)/a)^3)
def P2 (x : ℝ) := height*(1-3*((x-c)/ell)^2+2*((x-c)/ell)^3)

def p0d (x : ℝ) := 4*x^3
def p1d (x : ℝ) := 4*(1-(x-1)/a)^2
def p2d (x : ℝ) := height*(-6*((x-c)/ell)+6*((x-c)/ell)^2)/ell
def p0dd (x : ℝ) := 12*x^2
def p1dd (x : ℝ) := -8*(1-(x-1)/a)/a
def p2dd (x : ℝ) := height*(-6+12*((x-c)/ell))/ell^2

theorem P0d (x : ℝ) : HasDerivAt P0 (p0d x) x := by
  convert (hasDerivAt_id x).pow 4 using 1 <;> simp [P0,p0d] <;> ring
theorem P1d (x : ℝ) : HasDerivAt P1 (p1d x) x := by
  have hh := (((((hasDerivAt_id x).sub_const 1).div_const a).const_sub 1).pow 3).const_sub 1
  convert (hh.const_mul (4*a/3)).const_add 1 using 1 <;> simp [P1,p1d,a] <;> ring
theorem P2d (x : ℝ) : HasDerivAt P2 (p2d x) x := by
  have h := ((hasDerivAt_id x).sub_const c).div_const ell
  convert ((((h.pow 2).const_mul 3).const_sub 1).add ((h.pow 3).const_mul 2)).const_mul height using 1 <;>
    simp [P2,p2d,ell] <;> ring

theorem P0dd (x : ℝ) : HasDerivAt p0d (p0dd x) x := by
  convert ((hasDerivAt_id x).pow 3).const_mul 4 using 1 <;> simp [p0d,p0dd] <;> ring
theorem P1dd (x : ℝ) : HasDerivAt p1d (p1dd x) x := by
  convert (((((hasDerivAt_id x).sub_const 1).div_const a).const_sub 1).pow 2).const_mul 4 using 1 <;>
    simp [p1d,p1dd,a] <;> ring
theorem P2dd (x : ℝ) : HasDerivAt p2d (p2dd x) x := by
  have h := ((hasDerivAt_id x).sub_const c).div_const ell
  convert ((((h.const_mul (-6)).add ((h.pow 2).const_mul 6)).const_mul height).div_const ell) using 1 <;>
    simp [p2d,p2dd,ell] <;> ring

theorem joins : P0 1=P1 1 ∧ p0d 1=p1d 1 ∧ P1 c=P2 c ∧ p1d c=p2d c ∧ P2 L=0 ∧ p2d L=0 := by
  norm_num [P0,P1,P2,p0d,p1d,p2d,a,c,ell,L,height]

theorem raw_E1 :
    (∫ x in (0:ℝ)..1,(p0d x)^2)+(∫ x in (1:ℝ)..c,(p1d x)^2)+(∫ x in c..L,(p2d x)^2)<246 := by
  have h0 : (∫ x in (0:ℝ)..1,(p0d x)^2)=16/7 := by
    unfold p0d
    simp_rw [show ∀ x:ℝ,(4*x^3)^2=16*x^6 by intro;ring]
    rw [intervalIntegral.integral_const_mul,integral_pow]
    norm_num
  have h1 : (∫ x in (1:ℝ)..c,(p1d x)^2)=16*a/5 := by
    let F : ℝ→ℝ := fun x=>-(16*a/5)*(1-(x-1)/a)^5
    have hd (x : ℝ) : HasDerivAt F ((p1d x)^2) x := by
      convert (((((hasDerivAt_id x).sub_const 1).div_const a).const_sub 1).pow 5).const_mul (-(16*a/5)) using 1 <;>
        simp [F,p1d,a] <;> ring
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hd x)
      ((continuous_iff_continuousAt.mpr fun x=>(P1dd x).continuousAt).pow 2 |>.intervalIntegrable (μ:=volume) 1 c)
    rw [he]
    norm_num [F,a,c]
  have h2 : (∫ x in c..L,(p2d x)^2)=(6/5)*height^2/ell := by
    let F : ℝ→ℝ := fun x=>height^2/ell*(12*((x-c)/ell)^3-18*((x-c)/ell)^4+(36/5)*((x-c)/ell)^5)
    have hd (x : ℝ) : HasDerivAt F ((p2d x)^2) x := by
      have h := ((hasDerivAt_id x).sub_const c).div_const ell
      convert ((((h.pow 3).const_mul 12).sub ((h.pow 4).const_mul 18)).add ((h.pow 5).const_mul (36/5))).const_mul (height^2/ell) using 1 <;>
        simp [F,p2d,ell] <;> ring
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hd x)
      ((continuous_iff_continuousAt.mpr fun x=>(P2dd x).continuousAt).pow 2 |>.intervalIntegrable (μ:=volume) c L)
    rw [he]
    norm_num [F,a,c,L,ell,height]
  rw [h0,h1,h2]
  norm_num [a,ell,height]

theorem raw_E2 :
    (∫ x in (0:ℝ)..1,(p0dd x)^2)+(∫ x in (1:ℝ)..c,(p1dd x)^2)+(∫ x in c..L,(p2dd x)^2)<97300000 := by
  have h0 : (∫ x in (0:ℝ)..1,(p0dd x)^2)=144/5 := by
    unfold p0dd
    simp_rw [show ∀ x:ℝ,(12*x^2)^2=144*x^4 by intro;ring]
    rw [intervalIntegral.integral_const_mul,integral_pow]
    norm_num
  have h1 : (∫ x in (1:ℝ)..c,(p1dd x)^2)=64/(3*a) := by
    let F : ℝ→ℝ := fun x=>-(64/(3*a))*(1-(x-1)/a)^3
    have hd (x : ℝ) : HasDerivAt F ((p1dd x)^2) x := by
      convert (((((hasDerivAt_id x).sub_const 1).div_const a).const_sub 1).pow 3).const_mul (-(64/(3*a))) using 1 <;>
        simp [F,p1dd,a] <;> ring
    have hh : Continuous p1dd := by unfold p1dd;fun_prop
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hd x)
      ((hh.pow 2).intervalIntegrable (μ:=volume) 1 c)
    rw [he]
    norm_num [F,a,c]
  have h2 : (∫ x in c..L,(p2dd x)^2)=12*height^2/ell^3 := by
    let F : ℝ→ℝ := fun x=>height^2/ell^3*(36*((x-c)/ell)-72*((x-c)/ell)^2+48*((x-c)/ell)^3)
    have hd (x : ℝ) : HasDerivAt F ((p2dd x)^2) x := by
      have h := ((hasDerivAt_id x).sub_const c).div_const ell
      convert ((((h.const_mul 36).sub ((h.pow 2).const_mul 72)).add ((h.pow 3).const_mul 48))).const_mul (height^2/ell^3) using 1 <;>
        simp [F,p2dd,ell] <;> ring
    have hh : Continuous p2dd := by unfold p2dd;fun_prop
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hd x)
      ((hh.pow 2).intervalIntegrable (μ:=volume) c L)
    rw [he]
    norm_num [F,a,c,L,ell,height]
  rw [h0,h1,h2]
  norm_num [a,ell,height]

#print axioms raw_E1
#print axioms raw_E2
end EHReflect.Arithmetic.Quartic91
