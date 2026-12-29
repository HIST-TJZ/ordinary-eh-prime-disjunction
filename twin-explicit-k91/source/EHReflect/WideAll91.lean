import EHReflect.JoinBound91
import EHReflect.GenericPower224
import EHReflect.MovingBoard224
import Mathlib.Analysis.SpecialFunctions.Integrals
import EHReflect.WideRaw291
import EHReflect.SmoothJoin91
import EHReflect.SmoothEnergy91
import EHReflect.MovingLimitGeneric91
import EHReflect.MomentClamp

noncomputable section
namespace EHReflect.Arithmetic.Quartic91
open Set MeasureTheory Filter Topology
open scoped ContDiff
theorem corr_bounded_on {R : ℝ→ℝ} (hR : ContDiff ℝ ∞ R) {c o U : ℝ}
    (ho : 0≤o) (ho' : o≤1) :
    ∃ B,0≤B ∧ ∀ e,0<e → e≤1 → ∀ x∈Icc (0:ℝ) U,
      |corrD R c e o x|≤B ∧ |corrDD R c e o x|≤B := by
  have hR' := (contDiff_infty_iff_deriv.mp hR).2
  have hR'' := (contDiff_infty_iff_deriv.mp hR').2
  obtain ⟨A,hA,hA'⟩ := compact_bound hR.continuous 0 U
  obtain ⟨A1,hA1,hA1'⟩ := compact_bound hR'.continuous 0 U
  obtain ⟨A2,hA2,hA2'⟩ := compact_bound hR''.continuous 0 U
  obtain ⟨B,hB,hB'⟩ := sigma_bounds
  have hbd : Continuous (baseD R c) := (continuous_const.mul (continuous_id.sub continuous_const)).mul hR.continuous |>.add
    (((continuous_id.sub continuous_const).pow 2).mul hR'.continuous)
  have hbdd : Continuous (baseDD R c) :=
    ((continuous_const.mul hR.continuous).add ((continuous_const.mul (continuous_id.sub continuous_const)).mul hR'.continuous)).add
      (((continuous_id.sub continuous_const).pow 2).mul hR''.continuous)
  obtain ⟨D,hD,hD'⟩ := compact_bound hbd 0 U
  obtain ⟨E,hE,hE'⟩ := compact_bound hbdd 0 U
  let M := D+E+A*B+(4*A+2*A1)*B+A*B
  refine ⟨M,by unfold M;positivity,fun e he he' x hx=>?_⟩
  let q := (x-c)/e+o
  by_cases hq : q∈Icc (0:ℝ) 1
  · have hz : |(x-c)/e|≤1 := by
      apply abs_le.mpr
      change 0≤(x-c)/e+o ∧ (x-c)/e+o≤1 at hq
      constructor <;> linarith only [hq.1,hq.2,ho,ho']
    let z := (x-c)/e
    have hze : x-c=e*z := by unfold z;rw [mul_comm,div_mul_cancel₀ _ he.ne']
    have hz' : |z|≤1 := hz
    have hxx : |x-c|≤1 := by rw [hze];exact abs_term he he' hz'
    have hs : |Real.smoothTransition q|≤1 := by rw [abs_of_nonneg (Real.smoothTransition.nonneg _)];exact Real.smoothTransition.le_one _
    have hZ : |z^2|≤1 := by rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) hz'
    have hterm : |(x-c)^2*R x*deriv Real.smoothTransition q/e|≤A*B := by
      have heq : (x-c)^2*R x*deriv Real.smoothTransition q/e=e*z^2*R x*deriv Real.smoothTransition q := by
        rw [hze];field_simp [he.ne'];ring
      rw [heq,abs_mul,abs_mul,abs_mul,abs_of_pos he]
      exact mul_le_mul ((mul_le_mul (mul_le_one₀ he' (abs_nonneg _) hZ) (hA' _ hx) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) (hB' q).1 (abs_nonneg _) hA
    have hterm2 : |2*baseD R c x*deriv Real.smoothTransition q/e|≤(4*A+2*A1)*B := by
      have heq : 2*baseD R c x*deriv Real.smoothTransition q/e=
          (4*z*R x+2*e*z^2*deriv R x)*deriv Real.smoothTransition q := by
        unfold baseD;rw [hze];field_simp [he.ne'];ring
      rw [heq,abs_mul]
      apply mul_le_mul _ (hB' q).1 (abs_nonneg _) (by positivity)
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(4:ℝ)),
        abs_of_nonneg (by norm_num : 0≤(2:ℝ)),abs_of_pos he]
      have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hz' (show 0≤(4:ℝ) by norm_num)) (hA' _ hx) (abs_nonneg _) (by norm_num)
      have h₂ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left he' (show 0≤(2:ℝ) by norm_num)) hZ (abs_nonneg _) (by norm_num)) (hA1' _ hx) (abs_nonneg _) (by norm_num)
      linarith only [h₁,h₂]
    have hterm3 : |(x-c)^2*R x*deriv (deriv Real.smoothTransition) q/e^2|≤A*B := by
      have heq : (x-c)^2*R x*deriv (deriv Real.smoothTransition) q/e^2=
          z^2*R x*deriv (deriv Real.smoothTransition) q := by rw [hze];field_simp [he.ne'];ring
      rw [heq,abs_mul,abs_mul]
      exact mul_le_mul ((mul_le_mul hZ (hA' _ hx) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) (hB' q).2 (abs_nonneg _) (by simpa using hA)
    have h0 : |baseD R c x*Real.smoothTransition q|≤D :=
      (abs_mul _ _).le.trans ((mul_le_mul (hD' _ hx) hs (abs_nonneg _) hD).trans_eq (mul_one _))
    have h0' : |baseDD R c x*Real.smoothTransition q|≤E :=
      (abs_mul _ _).le.trans ((mul_le_mul (hE' _ hx) hs (abs_nonneg _) hE).trans_eq (mul_one _))
    change |baseD R c x*Real.smoothTransition q+(x-c)^2*R x*deriv Real.smoothTransition q/e|≤M ∧
      |baseDD R c x*Real.smoothTransition q+2*baseD R c x*deriv Real.smoothTransition q/e+(x-c)^2*R x*deriv (deriv Real.smoothTransition) q/e^2|≤M
    constructor
    · exact ((abs_add_le _ _).trans (add_le_add h0 hterm)).trans (by unfold M; linarith only [hD,hE,mul_nonneg hA hB,mul_nonneg (show 0≤4*A+2*A1 by positivity) hB])
    · exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h0' hterm2)) hterm3)).trans
        (by unfold M; linarith only [hD,hE,mul_nonneg hA hB,mul_nonneg (show 0≤4*A+2*A1 by positivity) hB])
  · have hh : q<0 ∨ 1<q := by simpa only [mem_Icc,not_and_or,not_le] using hq
    rcases hh with hh|hh
    · simp [corrD,corrDD,show (x-c)/e+o=q from rfl,Real.smoothTransition.zero_of_nonpos hh.le,sigma_d_left hh,sigma_dd_left hh,show 0≤M by unfold M;positivity]
    · simp only [corrD,corrDD,show (x-c)/e+o=q from rfl,Real.smoothTransition.one_of_one_le hh.le,sigma_d_right hh,sigma_dd_right hh,mul_zero,zero_div,add_zero,mul_one]
      exact ⟨(hD' _ hx).trans (by unfold M; linarith only [hD,hE,mul_nonneg hA hB,mul_nonneg (show 0≤4*A+2*A1 by positivity) hB]),(hE' _ hx).trans (by unfold M; linarith only [hD,hE,mul_nonneg hA hB,mul_nonneg (show 0≤4*A+2*A1 by positivity) hB])⟩


#print axioms corr_bounded_on
end EHReflect.Arithmetic.Quartic91

noncomputable section
namespace EHReflect.Arithmetic.Wide391
open Short Limit Filter Topology MeasureTheory
open scoped ContDiff Interval

def a : ℝ := 51/100
def c : ℝ := 1+a
def ell : ℝ := 219/100
def L : ℝ := c+ell
def height : ℝ := 1+3*a/3

def P0 (x : ℝ) := x^3
def P1 (x : ℝ) := 1+(3*a/3)*(1-(1-(x-1)/a)^3)
def P2 (x : ℝ) := height*(1-3*((x-c)/ell)^2+2*((x-c)/ell)^3)

def p0d (x : ℝ) := 3*x^2
def p1d (x : ℝ) := 3*(1-(x-1)/a)^2
def p2d (x : ℝ) := height*(-6*((x-c)/ell)+6*((x-c)/ell)^2)/ell
def p0dd (x : ℝ) := 6*x^1
def p1dd (x : ℝ) := -6*(1-(x-1)/a)/a
def p2dd (x : ℝ) := height*(-6+12*((x-c)/ell))/ell^2

theorem P0d (x : ℝ) : HasDerivAt P0 (p0d x) x := by
  convert (hasDerivAt_id x).pow 3 using 1 <;> simp [P0,p0d] <;> ring
theorem P1d (x : ℝ) : HasDerivAt P1 (p1d x) x := by
  have hh := (((((hasDerivAt_id x).sub_const 1).div_const a).const_sub 1).pow 3).const_sub 1
  convert (hh.const_mul (3*a/3)).const_add 1 using 1 <;> simp [P1,p1d,a] <;> ring
theorem P2d (x : ℝ) : HasDerivAt P2 (p2d x) x := by
  have h := ((hasDerivAt_id x).sub_const c).div_const ell
  convert ((((h.pow 2).const_mul 3).const_sub 1).add ((h.pow 3).const_mul 2)).const_mul height using 1 <;>
    simp [P2,p2d,ell] <;> ring

theorem P0dd (x : ℝ) : HasDerivAt p0d (p0dd x) x := by
  convert ((hasDerivAt_id x).pow 2).const_mul 3 using 1 <;> simp [p0d,p0dd] <;> ring
theorem P1dd (x : ℝ) : HasDerivAt p1d (p1dd x) x := by
  convert (((((hasDerivAt_id x).sub_const 1).div_const a).const_sub 1).pow 2).const_mul 3 using 1 <;>
    simp [p1d,p1dd,a] <;> ring
theorem P2dd (x : ℝ) : HasDerivAt p2d (p2dd x) x := by
  have h := ((hasDerivAt_id x).sub_const c).div_const ell
  convert ((((h.const_mul (-6)).add ((h.pow 2).const_mul 6)).const_mul height).div_const ell) using 1 <;>
    simp [p2d,p2dd,ell] <;> ring

theorem joins : P0 1=P1 1 ∧ p0d 1=p1d 1 ∧ P1 c=P2 c ∧ p1d c=p2d c ∧ P2 L=0 ∧ p2d L=0 := by
  norm_num [P0,P1,P2,p0d,p1d,p2d,a,c,ell,L,height]

theorem raw_E1 :
    (∫ x in (0:ℝ)..1,(p0d x)^2)+(∫ x in (1:ℝ)..c,(p1d x)^2)+(∫ x in c..L,(p2d x)^2)<(398/100:ℝ) := by
  have h0 : (∫ x in (0:ℝ)..1,(p0d x)^2)=9/5 := by
    unfold p0d
    simp_rw [show ∀ x:ℝ,(3*x^2)^2=9*x^4 by intro;ring]
    rw [intervalIntegral.integral_const_mul,integral_pow]
    norm_num
  have h1 : (∫ x in (1:ℝ)..c,(p1d x)^2)=9*a/5 := by
    let F : ℝ→ℝ := fun x=>-(9*a/5)*(1-(x-1)/a)^5
    have hd (x : ℝ) : HasDerivAt F ((p1d x)^2) x := by
      convert (((((hasDerivAt_id x).sub_const 1).div_const a).const_sub 1).pow 5).const_mul (-(9*a/5)) using 1 <;>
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
    (∫ x in (0:ℝ)..1,(p0dd x)^2)+(∫ x in (1:ℝ)..c,(p1dd x)^2)+(∫ x in c..L,(p2dd x)^2)<(382/10:ℝ) := by
  have h0 : (∫ x in (0:ℝ)..1,(p0dd x)^2)=36/3 := by
    unfold p0dd
    simp_rw [show ∀ x:ℝ,(6*x^1)^2=36*x^2 by intro;ring]
    rw [intervalIntegral.integral_const_mul,integral_pow]
    norm_num
  have h1 : (∫ x in (1:ℝ)..c,(p1dd x)^2)=36/(3*a) := by
    let F : ℝ→ℝ := fun x=>-(36/(3*a))*(1-(x-1)/a)^3
    have hd (x : ℝ) : HasDerivAt F ((p1dd x)^2) x := by
      convert (((((hasDerivAt_id x).sub_const 1).div_const a).const_sub 1).pow 3).const_mul (-(36/(3*a))) using 1 <;>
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
end EHReflect.Arithmetic.Wide391

noncomputable section
namespace EHReflect.Arithmetic.Wide291
open Set MeasureTheory Filter Topology
open scoped ContDiff
open Quartic91 (step step_smooth step_zero step_one)
def R1 (x : ℝ) := (20000/7803)*(x-1) - 251/51
def R2 (x : ℝ) := -(7005820000/3035499651)*(x-c) - 13400/15987
def R3 (x : ℝ) := -(2680000/10503459)*(x-L) - 13400/15987

theorem factor1 (x : ℝ) : P1 x-P0 x=(x-1)^2*R1 x := by unfold P1 P0 R1 a;ring
theorem factor2 (x : ℝ) : P2 x-P1 x=(x-c)^2*R2 x := by unfold P2 P1 R2 c ell height a;ring
theorem factor3 (x : ℝ) : -P2 x=(x-L)^2*R3 x := by unfold P2 R3 L c ell height a;ring

def smooth (e x : ℝ) :=
  P0 x+(x-1)^2*R1 x*step 1 e x+(x-c)^2*R2 x*step c e x+(x-L)^2*R3 x*step (L-e) e x
theorem smooth_smooth (e : ℝ) : ContDiff ℝ ∞ (smooth e) := by
  have h1 := step_smooth 1 e
  have h2 := step_smooth c e
  have h3 := step_smooth (L-e) e
  have hP : ContDiff ℝ ∞ P0 := contDiff_id.pow _
  have hr1 : ContDiff ℝ ∞ R1 := by unfold R1; exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const
  have hr2 : ContDiff ℝ ∞ R2 := by unfold R2;exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const
  have hr3 : ContDiff ℝ ∞ R3 := by unfold R3;exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const
  unfold smooth
  exact ((hP.add (((contDiff_id.sub contDiff_const).pow 2 |>.mul hr1).mul h1)).add (((contDiff_id.sub contDiff_const).pow 2 |>.mul hr2).mul h2)).add (((contDiff_id.sub contDiff_const).pow 2 |>.mul hr3).mul h3)

theorem smooth_left {e x : ℝ} (he : 0<e) (he' : e≤ell) (hx : x≤1) : smooth e x=P0 x := by
  have hc : x≤c := by unfold c a;linarith
  have hL : x≤L-e := by unfold L c a ell at *;linarith
  simp [smooth,step_zero he hx,step_zero he hc,step_zero he hL]

theorem smooth_right {e x : ℝ} (he : 0<e) (he' : e≤ell) (hx : L≤x) : smooth e x=0 := by
  have hc : c+e≤x := by unfold L at hx;linarith
  have h1 : 1+e≤x := by unfold c a at hc;linarith
  rw [smooth,step_one he h1,step_one he hc,step_one he (by linarith),mul_one,mul_one,mul_one,
    ← factor1,← factor2,← factor3]
  ring

theorem smooth_middle1 {e x : ℝ} (he : 0<e) (he' : e≤ell) (h1 : 1+e≤x) (h2 : x≤c) :
    smooth e x=P1 x := by
  have hL : x≤L-e := by unfold L;linarith
  simp only [smooth,step_one he h1,step_zero he h2,step_zero he hL,mul_one,mul_zero,add_zero]
  rw [← factor1];ring

theorem smooth_middle2 {e x : ℝ} (he : 0<e) (he' : e≤ell) (h1 : c+e≤x) (h2 : x≤L-e) :
    smooth e x=P2 x := by
  have h0 : 1+e≤x := by unfold c a at h1;linarith
  simp only [smooth,step_one he h0,step_one he h1,step_zero he h2,mul_one,mul_zero,add_zero]
  rw [← factor1,← factor2];ring

def clip (e x : ℝ) := if x≤1 then 1 else smooth e x/x^2

theorem clip_actual {e x : ℝ} (he : 0<e) (he' : e≤ell) : x^2*clip e x=smooth e x := by
  unfold clip
  split
  · rw [smooth_left he he' ‹x≤1›,P0,mul_one]
  · have hx : 0<x := by linarith
    field_simp [hx.ne']

theorem clip_smooth {e : ℝ} (he : 0<e) (he' : e≤ell) : ContDiff ℝ ∞ (clip e) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x<1
  · apply ContDiffAt.congr_of_eventuallyEq (f:=fun _ : ℝ=>1) contDiffAt_const
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [clip,hy.le]
  · have hx' : 0<x := by linarith
    have h : ContDiffAt ℝ ∞ (fun y=>smooth e y/y^2) x :=
      (smooth_smooth e).contDiffAt.div ((contDiff_id.pow 2).contDiffAt) (pow_ne_zero _ hx'.ne')
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx'] with y hy
    unfold clip
    split
    · rw [smooth_left he he' ‹y≤1›,P0,div_self (pow_ne_zero _ hy.ne')]
    · rfl

theorem clip_info {e : ℝ} (he : 0<e) (he' : e≤ell) :
    WidePower224.Clip L (clip e) := by
  refine ⟨by norm_num [L,c,a,ell],by norm_num [L,c,a,ell],clip_smooth he he',
    fun x hx=>if_pos hx,?_⟩
  intro x hx
  have h : ¬x≤1 := by unfold L c a ell at hx;linarith
  rw [clip,if_neg h,smooth_right he he' hx,zero_div]


#print axioms clip_info
end EHReflect.Arithmetic.Wide291

noncomputable section
namespace EHReflect.Arithmetic.Wide291
open Set MeasureTheory Filter Topology
open scoped ContDiff
open Quartic91 (corr corrD corrDD corr_deriv corr_deriv2 corr_bounded_on compact_bound step)

theorem R1_smooth : ContDiff ℝ ∞ R1 := by unfold R1;exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const
theorem R2_smooth : ContDiff ℝ ∞ R2 := by unfold R2;exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const
theorem R3_smooth : ContDiff ℝ ∞ R3 := by unfold R3;exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const

theorem smooth_eq_corr {e : ℝ} (he : 0<e) : smooth e = fun x=>P0 x+corr R1 1 e 0 x+corr R2 c e 0 x+corr R3 L e 1 x := by
  funext x
  unfold smooth corr step
  simp only [add_zero]
  rw [show (x-(L-e))/e=(x-L)/e+1 by field_simp [he.ne'];ring]

theorem smooth_d {e : ℝ} (he : 0<e) (x : ℝ) :
    deriv (smooth e) x=p0d x+corrD R1 1 e 0 x+corrD R2 c e 0 x+corrD R3 L e 1 x := by
  rw [smooth_eq_corr he]
  exact ((((P0d x).add (corr_deriv R1_smooth 1 e 0 x)).add (corr_deriv R2_smooth c e 0 x)).add
    (corr_deriv R3_smooth L e 1 x)).deriv

theorem smooth_dd {e : ℝ} (he : 0<e) (x : ℝ) :
    deriv (deriv (smooth e)) x=p0dd x+corrDD R1 1 e 0 x+corrDD R2 c e 0 x+corrDD R3 L e 1 x := by
  rw [show deriv (smooth e)=fun x=>p0d x+corrD R1 1 e 0 x+corrD R2 c e 0 x+corrD R3 L e 1 x from funext (smooth_d he)]
  exact ((((P0dd x).add (corr_deriv2 R1_smooth 1 e 0 x)).add (corr_deriv2 R2_smooth c e 0 x)).add
    (corr_deriv2 R3_smooth L e 1 x)).deriv

theorem smooth_bounded : ∃ B,0≤B ∧ ∀ e,0<e → e≤1 → ∀ x∈Icc (0:ℝ) L,
    |deriv (smooth e) x|≤B ∧ |deriv (deriv (smooth e)) x|≤B := by
  obtain ⟨B1,h1,h1'⟩ := corr_bounded_on (U:=L) R1_smooth (c:=1) (o:=0) le_rfl zero_le_one
  obtain ⟨B2,h2,h2'⟩ := corr_bounded_on (U:=L) R2_smooth (c:=c) (o:=0) le_rfl zero_le_one
  obtain ⟨B3,h3,h3'⟩ := corr_bounded_on (U:=L) R3_smooth (c:=L) (o:=1) zero_le_one le_rfl
  obtain ⟨A,hA,hA'⟩ := compact_bound (continuous_iff_continuousAt.mpr fun x=>(P0dd x).continuousAt) 0 L
  have hp : Continuous p0dd := continuous_const.mul (continuous_id.pow 0)
  obtain ⟨C,hC,hC'⟩ := compact_bound hp 0 L
  refine ⟨A+C+B1+B2+B3,by positivity,fun e he he' x hx=>?_⟩
  rw [smooth_d he,smooth_dd he]
  constructor
  · exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
       (add_le_add ((abs_add_le _ _).trans (add_le_add (hA' _ hx) (h1' e he he' x hx).1)) (h2' e he he' x hx).1))
       (h3' e he he' x hx).1)).trans (by linarith)
  · exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
       (add_le_add ((abs_add_le _ _).trans (add_le_add (hC' _ hx) (h1' e he he' x hx).2)) (h2' e he he' x hx).2))
       (h3' e he he' x hx).2)).trans (by linarith)

#print axioms smooth_bounded
end EHReflect.Arithmetic.Wide291

noncomputable section
namespace EHReflect.Arithmetic.Wide291
open Set MeasureTheory Filter Topology
open scoped ContDiff Interval
open intervalIntegral

open Quartic91 (eq_derivs energy_eq_open energy_subinterval energy_band)

theorem energy_sum_bound {F G0 G1 G2 : ℝ→ℝ} {e B : ℝ}
    (he : 0<e) (he' : e≤a/3)
    (hc : Continuous F) (h0c : Continuous G0) (h1c : Continuous G1) (h2c : Continuous G2)
    (hbound : ∀ x∈Icc (0:ℝ) L,|F x|≤B)
    (h0 : ∀ x∈Ioo (0:ℝ) 1,F x=G0 x)
    (h1 : ∀ x∈Ioo (1+e) c,F x=G1 x)
    (h2 : ∀ x∈Ioo (c+e) (L-e),F x=G2 x) :
    (∫ x in (0:ℝ)..L,(F x)^2)≤
      (∫ x in (0:ℝ)..1,(G0 x)^2)+(∫ x in (1:ℝ)..c,(G1 x)^2)+(∫ x in c..L,(G2 x)^2)+3*e*B^2 := by
  have hr0 : 0≤(1:ℝ) := zero_le_one
  have hr1 : (1:ℝ)≤1+e := by linarith
  have hr2 : 1+e≤c := by unfold c a at *;linarith
  have hr3 : c≤c+e := by linarith
  have hr4 : c+e≤L-e := by unfold L c a ell at *;linarith
  have hr5 : L-e≤L := by linarith
  have ha := hc.pow 2
  have hx0 := intervalIntegral.integral_add_adjacent_intervals (ha.intervalIntegrable (μ:=volume) 0 1) (ha.intervalIntegrable (μ:=volume) 1 (1+e))
  have hx1 := intervalIntegral.integral_add_adjacent_intervals (ha.intervalIntegrable (μ:=volume) 0 (1+e)) (ha.intervalIntegrable (μ:=volume) (1+e) c)
  have hx2 := intervalIntegral.integral_add_adjacent_intervals (ha.intervalIntegrable (μ:=volume) 0 c) (ha.intervalIntegrable (μ:=volume) c (c+e))
  have hx3 := intervalIntegral.integral_add_adjacent_intervals (ha.intervalIntegrable (μ:=volume) 0 (c+e)) (ha.intervalIntegrable (μ:=volume) (c+e) (L-e))
  have hx4 := intervalIntegral.integral_add_adjacent_intervals (ha.intervalIntegrable (μ:=volume) 0 (L-e)) (ha.intervalIntegrable (μ:=volume) (L-e) L)
  have hp0 := energy_eq_open hr0 h0
  have hp1 := energy_eq_open hr2 h1
  have hp2 := energy_eq_open hr4 h2
  have hq1 := (energy_eq_open hr2 h1).le.trans (energy_subinterval h1c hr1 hr2 le_rfl)
  have hq2 := (energy_eq_open hr4 h2).le.trans (energy_subinterval h2c hr3 hr4 hr5)
  have hb0 := energy_band hc hr1 (fun x hx=>hbound x ⟨hr0.trans hx.1,hx.2.trans (hr2.trans (hr3.trans (hr4.trans hr5)))⟩)
  have hb1 := energy_band hc hr3 (fun x hx=>hbound x ⟨(hr0.trans (hr1.trans hr2)).trans hx.1,hx.2.trans (hr4.trans hr5)⟩)
  have hb2 := energy_band hc hr5 (fun x hx=>hbound x ⟨(hr0.trans (hr1.trans (hr2.trans (hr3.trans hr4)))).trans hx.1,hx.2⟩)
  linarith only [hx0,hx1,hx2,hx3,hx4,hp0,hq1,hq2,hb0,hb1,hb2]

theorem smooth_energy_exists :
    ∃ e,0<e ∧ e≤ell ∧
    (∫ x in (0:ℝ)..L,(deriv (smooth e) x)^2)<(398/100:ℝ) ∧
    (∫ x in (0:ℝ)..L,(deriv (deriv (smooth e)) x)^2)<(382/10:ℝ) := by
  obtain ⟨B,hB,hbound⟩ := smooth_bounded
  let S1 := (∫ x in (0:ℝ)..1,(p0d x)^2)+(∫ x in (1:ℝ)..c,(p1d x)^2)+(∫ x in c..L,(p2d x)^2)
  let S2 := (∫ x in (0:ℝ)..1,(p0dd x)^2)+(∫ x in (1:ℝ)..c,(p1dd x)^2)+(∫ x in c..L,(p2dd x)^2)
  have h1 : S1<(398/100:ℝ) := raw_E1
  have h2 : S2<(382/10:ℝ) := raw_E2
  let e := min (a/3) (min ((398/100-S1)/(6*(B^2+1))) ((382/10-S2)/(6*(B^2+1))))
  have he : 0<e := lt_min (by norm_num [a,ell]) (lt_min (div_pos (sub_pos.mpr h1) (by positivity)) (div_pos (sub_pos.mpr h2) (by positivity)))
  have hel : e≤a/3 := min_le_left _ _
  have hel' : e≤ell := hel.trans (by norm_num [a,ell])
  have he1 : e≤1 := hel.trans (by norm_num [a,ell])
  have hb := hbound e he he1
  have hC := smooth_smooth e
  have hD := (contDiff_infty_iff_deriv.mp hC).2
  have hDD := (contDiff_infty_iff_deriv.mp hD).2
  have hp0 : ∀ x∈Ioo (0:ℝ) 1,deriv (smooth e) x=p0d x ∧ deriv (deriv (smooth e)) x=p0dd x := by
    intro x hx
    have hh := eq_derivs (F:=smooth e) (G:=P0) (fun t ht=>smooth_left he hel' ht.2.le) hx
    rwa [show deriv P0=p0d from funext (fun t=>(P0d t).deriv),(P0dd x).deriv] at hh
  have hp1 : ∀ x∈Ioo (1+e) c,deriv (smooth e) x=p1d x ∧ deriv (deriv (smooth e)) x=p1dd x := by
    intro x hx
    have hh := eq_derivs (F:=smooth e) (G:=P1) (fun t ht=>smooth_middle1 he hel' ht.1.le ht.2.le) hx
    rwa [show deriv P1=p1d from funext (fun t=>(P1d t).deriv),(P1dd x).deriv] at hh
  have hp2 : ∀ x∈Ioo (c+e) (L-e),deriv (smooth e) x=p2d x ∧ deriv (deriv (smooth e)) x=p2dd x := by
    intro x hx
    have hh := eq_derivs (F:=smooth e) (G:=P2) (fun t ht=>smooth_middle2 he hel' ht.1.le ht.2.le) hx
    rwa [show deriv P2=p2d from funext (fun t=>(P2d t).deriv),(P2dd x).deriv] at hh
  have hI1 := energy_sum_bound he hel hD.continuous
    (continuous_iff_continuousAt.mpr fun x=>(P0dd x).continuousAt)
    (continuous_iff_continuousAt.mpr fun x=>(P1dd x).continuousAt)
    (continuous_iff_continuousAt.mpr fun x=>(P2dd x).continuousAt)
    (fun x hx=>(hb x hx).1) (fun x hx=>(hp0 x hx).1) (fun x hx=>(hp1 x hx).1) (fun x hx=>(hp2 x hx).1)
  have hh0 : Continuous p0dd := continuous_const.mul (continuous_id.pow 0)
  have hh1 : Continuous p1dd := (continuous_const.mul (continuous_const.sub ((continuous_id.sub continuous_const).div_const _))).div_const _
  have hh2 : Continuous p2dd := (continuous_const.mul (continuous_const.add (continuous_const.mul ((continuous_id.sub continuous_const).div_const _)))).div_const _
  have hI2 := energy_sum_bound he hel hDD.continuous hh0 hh1 hh2
    (fun x hx=>(hb x hx).2) (fun x hx=>(hp0 x hx).2) (fun x hx=>(hp1 x hx).2) (fun x hx=>(hp2 x hx).2)
  have heq1 : e≤(398/100-S1)/(6*(B^2+1)) := (min_le_right _ _).trans (min_le_left _ _)
  have heq2 : e≤(382/10-S2)/(6*(B^2+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hn := mul_nonneg he.le (sq_nonneg B)
  have h₁ := (le_div_iff₀ (show 0<6*(B^2+1) by positivity)).mp heq1
  have h₂ := (le_div_iff₀ (show 0<6*(B^2+1) by positivity)).mp heq2
  have hcost : 3*e*B^2<e*(6*(B^2+1)) := by
    calc
      3*e*B^2 = 3*(e*B^2) := by ring
      _ ≤ 6*(e*B^2) := mul_le_mul_of_nonneg_right (by norm_num) hn
      _ < 6*(e*B^2)+6*e := lt_add_of_pos_right _ (by positivity)
      _ = _ := by ring
  have ht1 := hcost.trans_le h₁
  have ht2 := hcost.trans_le h₂
  change _≤S1+3*e*B^2 at hI1
  change _≤S2+3*e*B^2 at hI2
  exact ⟨e,he,hel',hI1.trans_lt (by simpa only [add_comm S1] using (lt_sub_iff_add_lt.mp ht1)),
    hI2.trans_lt (by simpa only [add_comm S2] using (lt_sub_iff_add_lt.mp ht2))⟩

#print axioms smooth_energy_exists
end EHReflect.Arithmetic.Wide291

noncomputable section
namespace EHReflect.Arithmetic.Wide291
open Short Limit Filter Topology MeasureTheory Set
open scoped ContDiff Interval
open DirectMark224
open Quartic91 (deriv_const_right)

def physical (e h x : ℝ) := smooth e (x/h)

theorem physical_smooth (e h : ℝ) : ContDiff ℝ ∞ (physical e h) :=
  (smooth_smooth e).comp (contDiff_id.div_const _)

theorem physical_deriv (e h x : ℝ) : deriv (physical e h) x=deriv (smooth e) (x/h)/h := by
  have hC := smooth_smooth e
  have hh := (hC.differentiable (by simp) _).hasDerivAt.comp x ((hasDerivAt_id x).div_const h)
  convert hh.deriv using 1 <;> simp [physical,Function.comp_def,div_eq_mul_inv]

theorem physical_dd (e h x : ℝ) : deriv (deriv (physical e h)) x=deriv (deriv (smooth e)) (x/h)/h^2 := by
  rw [show deriv (physical e h)=fun x=>deriv (smooth e) (x/h)/h from funext (physical_deriv e h)]
  have hC := (contDiff_infty_iff_deriv.mp (smooth_smooth e)).2
  have hh := ((hC.differentiable (by simp) _).hasDerivAt.comp x ((hasDerivAt_id x).div_const h)).div_const h
  convert hh.deriv using 1 <;> simp [Function.comp_def,div_eq_mul_inv] <;> ring

theorem physical_support {e h : ℝ} (he : 0<e) (he' : e≤ell) (hh : 0<h) :
    ∀ x,L*h≤x → physical e h x=0 := fun x hx=>smooth_right he he' ((le_div_iff₀ hh).mpr hx)

theorem smooth_d_zero {e x : ℝ} (he : 0<e) (he' : e≤ell) (hx : L<x) :
    deriv (smooth e) x=0 := deriv_const_right hx (fun t ht=>smooth_right he he' ht.le)

theorem smooth_dd_zero {e x : ℝ} (he : 0<e) (he' : e≤ell) (hx : L<x) :
    deriv (deriv (smooth e)) x=0 := deriv_const_right hx (fun t ht=>smooth_d_zero he he' ht)

theorem zero_tail {F : ℝ→ℝ} (h : ∀ x,L<x → F x=0) {z : ℝ} (hz : L≤z) :
    (∫ x in L..z,(F x)^2)=0 := by
  rw [intervalIntegral.integral_of_le hz]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  rw [h _ hx.1];simp

theorem physical_energy1 {e h : ℝ} (he : 0<e) (he' : e≤ell) (hh : 0<h) (hr : L*h≤1) :
    energy497 (physical e h)=(∫ x in (0:ℝ)..L,(deriv (smooth e) x)^2)/h := by
  unfold energy497
  simp_rw [physical_deriv,div_pow,div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const]
  change (∫ x in (0:ℝ)..1,(deriv (smooth e) (x/h))^2)*(h^2)⁻¹=_
  rw [intervalIntegral.integral_comp_div (f:=fun x=>(deriv (smooth e) x)^2) hh.ne']
  simp only [zero_div,one_div,smul_eq_mul]
  have hz := (le_div_iff₀ hh).mpr hr
  have hC := (contDiff_infty_iff_deriv.mp (smooth_smooth e)).2.continuous.pow 2
  have hA := intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable (μ:=volume) 0 L) (hC.intervalIntegrable (μ:=volume) L (1/h))
  rw [zero_tail (fun _ hx=>smooth_d_zero he he' hx) hz,add_zero] at hA
  rw [one_div] at hA
  rw [← hA]
  field_simp [hh.ne'];ring

theorem physical_energy2 {e h : ℝ} (he : 0<e) (he' : e≤ell) (hh : 0<h) (hr : L*h≤1) :
    cumulative (deriv (deriv (physical e h))) 1=(∫ x in (0:ℝ)..L,(deriv (deriv (smooth e)) x)^2)/h^3 := by
  unfold cumulative
  simp_rw [physical_dd,div_pow,div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const]
  change (∫ x in (0:ℝ)..1,(deriv (deriv (smooth e)) (x/h))^2)*((h^2)^2)⁻¹=_
  rw [intervalIntegral.integral_comp_div (f:=fun x=>(deriv (deriv (smooth e)) x)^2) hh.ne']
  simp only [zero_div,one_div,smul_eq_mul]
  have hz := (le_div_iff₀ hh).mpr hr
  have hC := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (smooth_smooth e)).2).2.continuous.pow 2
  have hA := intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable (μ:=volume) 0 L) (hC.intervalIntegrable (μ:=volume) L (1/h))
  rw [zero_tail (fun _ hx=>smooth_dd_zero he he' hx) hz,add_zero] at hA
  rw [one_div] at hA
  rw [← hA]
  field_simp [hh.ne'];ring

theorem physical_exists {h : ℝ} (hh : 0<h) (hr : L*h≤1) :
    ∃ e B,0<e ∧ e≤ell ∧ WidePower224.Clip L (clip e) ∧
      ContDiff ℝ ∞ (physical e h) ∧ SmoothCost 8 B (physical e h) ∧ Ends (physical e h) ∧
      (∀ x,L*h<x → physical e h x=0) ∧
      energy497 (physical e h)≤(398/100)/h ∧ cumulative (deriv (deriv (physical e h))) 1≤(382/10)/h^3 := by
  obtain ⟨e,he,he',hE1,hE2⟩ := smooth_energy_exists
  have hc := physical_smooth e h
  have hs := physical_support he he' hh
  have hends : Ends (physical e h) := fun x hx=>hs _ (hr.trans hx)
  obtain ⟨B,hB⟩ := Four.smooth_cost (b:=1) hc (fun x hx=>hends _ hx.le) 8
  refine ⟨e,B,he,he',clip_info he he',hc,hB,hends,fun x hx=>hs _ hx.le,?_,?_⟩
  · rw [physical_energy1 he he' hh hr];exact div_le_div_of_nonneg_right hE1.le hh.le
  · rw [physical_energy2 he he' hh hr];exact div_le_div_of_nonneg_right hE2.le (by positivity)

#print axioms physical_exists
end EHReflect.Arithmetic.Wide291

noncomputable section
namespace EHReflect.Arithmetic.Wide291
open Short Limit Filter Topology MeasureTheory Moments Finset
open DirectMark224

def truePay (F : ℝ→ℝ) (X : ℕ) (b : ℝ) (g : Parts→ℝ) : Payoff :=
  fun x T Z=>g (topUp x)*(completed (Real.log X) 2 T*GenericShield224.shieldAt F X b Z)
def idealPay (F : ℝ→ℝ) (X : ℕ) (b : ℝ) (g : Parts→ℝ) : Payoff :=
  fun x T Z=>g (topUp x)*(sieve (Real.log X) (complete 2 (1-x.sum)) T*GenericShield224.shieldAt F X b Z)
theorem shifted_actual {e h : ℝ} (he : 0<e) (he' : e≤ell) (hh : 0<h)
    (X : ℕ) {T : ℕ} (ht : Squarefree T) (y : ℝ) :
    |sieve (Real.log X) (complete 2 y) T-sieve (Real.log X) (WidePower224.short 2 h y (clip e)) T|=
      h^2*|sieve (Real.log X) (slide (physical e h) (y-part (Real.log X) T)) T| := by
  rw [WidePower224.shifted_abs (clip_info he he') X 2 ht y hh]
  congr 2
  unfold weightAt
  congr 1
  funext x
  have hL : 0<L := by norm_num [L,c,a,ell]
  have hs : L*(x/(L*h)+(y-part (Real.log X) T)/(L*h))=(x+(y-part (Real.log X) T))/h := by
    field_simp [hh.ne',hL.ne'];ring
  rw [rescale,slide,WidePower224.reverse,hs,clip_actual he he']
  rfl

theorem clamp_row {F : ℝ→ℝ} {o : Mode} {X k : ℕ} {b h : ℝ} {g : Parts→ℝ}
    (ho : o.Allowed) (hh : 0<h) (hn : ∀ t,0≤g t)
    (hs : ∀ x,(g∘topUp) x≠0 → 2*h<1-x.sum)
    (hl : 0<Real.log X) (hg : Real.log 3/Real.log X≤h) :
    Clamped (drift h X) (o.charge X k (truePay F X b g)) (o.charge X k (idealPay F X b g)) := by
  apply ho.charge_clamp
  intro x T Z hx ht _
  by_cases he : (g∘topUp) x=0
  · change g (topUp x)=0 at he
    simp only [Clamped,truePay,idealPay,he,zero_mul,mul_zero,le_refl,and_self]
  exact (compare_point224 (j:=2) (by simp) hl hh hg (hs x he) hx ht).scale (hn _) (GenericShield224.nn F b _ _)

theorem error_row {F : ℝ→ℝ} {o : Mode} {X k : ℕ} {b h e : ℝ} {g : Parts→ℝ}
    (ho : o.Allowed) (hh : 0<h) (he : 0<e) (he' : e≤ell) (hn : ∀ t,0≤g t) :
    |o.charge X k (idealPay F X b g)-
      (WidePower224.test (clip e) F 2 h b g).observed o X k {1}|≤
      h^2*o.charge X k (movePayGeneric F X b (g∘topUp) (physical e h)) := by
  rw [WidePower224.test,Test.plain_charge,← Mode.charge_mul]
  apply ho.charge_error
  intro x T Z _ ht _
  change |g (topUp x)*(sieve (Real.log X) (complete 2 (1-x.sum)) T*GenericShield224.shieldAt F X b Z)-
    g (topUp x)*(sieve (Real.log X) (WidePower224.short 2 h (1-x.sum) (clip e)) T*GenericShield224.shieldAt F X b Z)|≤_
  rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg (hn _),abs_of_nonneg (show 0≤GenericShield224.shieldAt F X b Z from GenericShield224.nn F b (Real.log X) Z),
    shifted_actual he he' hh X ht.sq]
  simp only [movePayGeneric,absPayGeneric,Function.comp_apply]
  exact le_of_eq (by ring)

#print axioms shifted_actual
#print axioms error_row
end EHReflect.Arithmetic.Wide291

noncomputable section
namespace EHReflect.Arithmetic.Wide291
open Short Limit Filter Topology MeasureTheory Moments Finset
open DirectMark224

def w (h : ℝ) := (16/100)*h
def lam0 : ℝ := 8/10
def lam1 (h : ℝ) := (62/10)/(h*Real.sqrt h)
theorem wpos {h : ℝ} (hh : 0<h) : 0<w h := by unfold w;positivity
theorem lam0pos : 0<lam0 := by norm_num [lam0]
theorem lam1pos {h : ℝ} (hh : 0<h) : 0<lam1 h := by unfold lam1;positivity

theorem rate_scaling {h : ℝ} (hh : 0<h) :
    rate (w h) lam0 (lam1 h) ((398/100)/h) ((382/10)/h^3) =
      (3094363/310000)/h := by
  have hs := Real.sqrt_pos.2 hh
  have hsq := Real.sq_sqrt hh.le
  unfold rate w lam1 lam0
  rw [Real.sqrt_mul (by norm_num : 0≤(16/100:ℝ))]
  have hsr : Real.sqrt (16/100:ℝ)=4/10 := by
    rw [show (16/100:ℝ)=(4/10)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [hsr,← hsq,Real.sqrt_sq hs.le]
  field_simp [hs.ne'] <;> ring_nf
  rw [show Real.sqrt h ^ 3=Real.sqrt h*h by rw [pow_succ,hsq,mul_comm]]
  ring

theorem coarse_rate {h : ℝ} (hh : 0<h) :
    (67/10)*rate (w h) lam0 (lam1 h) ((398/100)/h) ((382/10)/h^3)<67/h := by
  rw [rate_scaling hh,← mul_div_assoc]
  exact div_lt_div_of_pos_right (by norm_num) hh

theorem fine_rate {h : ℝ} (hh : 0<h) :
    (27/20)*rate (w h) lam0 (lam1 h) ((398/100)/h) ((382/10)/h^3)<(27/2)/h := by
  rw [rate_scaling hh,← mul_div_assoc]
  exact div_lt_div_of_pos_right (by norm_num) hh

theorem margin {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ} {b δ h C0 A : ℝ} {F : ℝ→ℝ} {o : Mode}
    (hF : GenericShield224.Profile F) (hC : energy497 F<C0)
    (he : EHAt (stride224 δ)) (hδ : 0<δ) (hb : 0<b) (hb' : b≤1)
    (hh : 0<h) (hLh : L*h≤1) (ho : o.Allowed) (hspan : 2*b+o.loss+δ≤h)
    (hRate : C0*rate (w h) lam0 (lam1 h) ((398/100)/h) ((382/10)/h^3) < A/h)
    (k : ℕ) {g : Parts→ℝ} (hc : Continuous g) (hn : ∀ t,0≤g t)
    (hs : ∀ t,firstVal t≤(856/100)*h → g t=0)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ι),GoodBase (S i))
    {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u : Filter ι),
      |o.charge (S i) k (truePay F (S i) b g)-dual k (mainPower 2 (GenericShield224.common u S F b)) g|≤
        A*h^1/b*(∫ t,g t ∂simplex k 1)+eps := by
  have hL : 0<L := by norm_num [L,c,a,ell]
  obtain ⟨e,B,he0,he',hclip,hsm,hcost,hends,hsupp,hE1,hE2⟩ := physical_exists hh hLh
  have hgs : ∀ t,firstVal t≤L*h → g t=0 := by
    intro t ht
    apply hs
    apply ht.trans
    unfold L c a ell;linarith
  obtain ⟨D,p⟩ := WidePower224.domain_exists hL ho hb hb' hδ hh hspan k hc hn hgs
  have hroom : ∀ x : Parts,x.length=k → inBox x → (g∘topUp) x≠0 →
      x.sum+(w h+2*(L*h))+2*b≤1-o.loss-δ := by
    intro x _ _ hx
    have hgt := lt_of_not_ge (mt (hs (topUp x)) hx)
    rw [top_first] at hgt
    unfold w L c a ell
    linarith
  have hclamp : ∀ x,(g∘topUp) x≠0 → 2*h<1-x.sum := by
    intro x hx
    have hgt := lt_of_not_ge (mt (hs (topUp x)) hx)
    rw [top_first] at hgt
    linarith
  let P := ∫ t,g t ∂simplex k 1
  have hPn : 0≤P := integral_nonneg hn
  let C := dual k (mainPower 2 (GenericShield224.common u S F b)) g
  have hP := (top_limit_at_level he k hc p.face).comp hS
  let T := A/h/b*P+eps/(3*h^2)
  have hT : rate (w h) lam0 (lam1 h) ((398/100)/h) ((382/10)/h^3)*((C0)/b*P)<T := by
    have h₁ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hRate).le hb.le) hPn
    have h₂ : 0<eps/(3*h^2) := by positivity
    unfold T
    linarith only [h₁,h₂,show rate (w h) lam0 (lam1 h) ((398/100)/h) ((382/10)/h^3)*(C0/b*P)=
        (C0*rate (w h) lam0 (lam1 h) ((398/100)/h) ((382/10)/h^3))/b*P by ring]
  have hmove := moving_limit_upper_generic hF hC he ho hδ hsm hcost hends hsupp hE1 hE2
    (mul_pos hL hh) (wpos hh) (by unfold w L c a ell;linarith)
    (by unfold w;unfold L c a ell at hLh;linarith) hb hb' lam0pos (lam1pos hh) p.bounded hroom hS hX hP hT
  have hsig := p.signed_limit_at_level hclip hF he hS hX 2
  change Tendsto (fun i=>(WidePower224.test (clip e) F 2 h b g).observed o (S i) k {1}) u (𝓝 C) at hsig
  have hgap := (log_gap_zero.comp hS).eventually (gt_mem_nhds hh)
  have hdrift : Tendsto (fun i=>drift h (S i)*|C|) u (𝓝 0) := by
    have ht := (((log_gap_zero.comp hS).div_const h).const_mul 6).mul_const |C|
    simpa only [zero_div,mul_zero,zero_mul] using ht
  have hsig' := (hsig.sub_const C).abs
  rw [sub_self,abs_zero] at hsig'
  filter_upwards [hmove,hS.eventually window_eventual,hgap,
    hsig'.eventually (gt_mem_nhds (show 0<eps/3 by positivity)),
    hdrift.eventually (gt_mem_nhds (show 0<eps/3 by positivity))]
    with i hm hw hg hsig' hd
  have hcl := clamp_row (F:=F) (k:=k) (b:=b) ho hh hn hclamp hw.log_pos hg.le
  have hdist := hcl.distance (show 0≤drift h (S i) by unfold drift;positivity) C
  have herr := error_row (F:=F) (X:=S i) (k:=k) (b:=b) (g:=g) ho hh he0 he' hn
  have hM := mul_le_mul_of_nonneg_left hm (pow_nonneg hh.le 2)
  have hM' : h^2*T=A*h^1/b*P+eps/3 := by
    unfold T
    field_simp [hh.ne',hb.ne']
    <;> ring
  rw [hM'] at hM
  have htri := abs_sub_le (o.charge (S i) k (idealPay F (S i) b g))
    ((WidePower224.test (clip e) F 2 h b g).observed o (S i) k {1}) C
  change |o.charge (S i) k (truePay F (S i) b g)-C|≤A*h^1/b*P+eps
  linarith only [hdist,htri,herr,hM,hsig',hd]

#print axioms margin
end EHReflect.Arithmetic.Wide291

noncomputable section
namespace EHReflect.Arithmetic.Wide391
open Set MeasureTheory Filter Topology
open scoped ContDiff
open Quartic91 (step step_smooth step_zero step_one)
def R1 (x : ℝ) := (7399/2601)*(x-1) - 151/17
def R2 (x : ℝ) := -(10797730000/3035499651)*(x-c) - 15100/15987
def R3 (x : ℝ) := -(3020000/10503459)*(x-L) - 15100/15987

theorem factor1 (x : ℝ) : P1 x-P0 x=(x-1)^2*R1 x := by unfold P1 P0 R1 a;ring
theorem factor2 (x : ℝ) : P2 x-P1 x=(x-c)^2*R2 x := by unfold P2 P1 R2 c ell height a;ring
theorem factor3 (x : ℝ) : -P2 x=(x-L)^2*R3 x := by unfold P2 R3 L c ell height a;ring

def smooth (e x : ℝ) :=
  P0 x+(x-1)^2*R1 x*step 1 e x+(x-c)^2*R2 x*step c e x+(x-L)^2*R3 x*step (L-e) e x
theorem smooth_smooth (e : ℝ) : ContDiff ℝ ∞ (smooth e) := by
  have h1 := step_smooth 1 e
  have h2 := step_smooth c e
  have h3 := step_smooth (L-e) e
  have hP : ContDiff ℝ ∞ P0 := contDiff_id.pow _
  have hr1 : ContDiff ℝ ∞ R1 := by unfold R1; exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const
  have hr2 : ContDiff ℝ ∞ R2 := by unfold R2;exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const
  have hr3 : ContDiff ℝ ∞ R3 := by unfold R3;exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const
  unfold smooth
  exact ((hP.add (((contDiff_id.sub contDiff_const).pow 2 |>.mul hr1).mul h1)).add (((contDiff_id.sub contDiff_const).pow 2 |>.mul hr2).mul h2)).add (((contDiff_id.sub contDiff_const).pow 2 |>.mul hr3).mul h3)

theorem smooth_left {e x : ℝ} (he : 0<e) (he' : e≤ell) (hx : x≤1) : smooth e x=P0 x := by
  have hc : x≤c := by unfold c a;linarith
  have hL : x≤L-e := by unfold L c a ell at *;linarith
  simp [smooth,step_zero he hx,step_zero he hc,step_zero he hL]

theorem smooth_right {e x : ℝ} (he : 0<e) (he' : e≤ell) (hx : L≤x) : smooth e x=0 := by
  have hc : c+e≤x := by unfold L at hx;linarith
  have h1 : 1+e≤x := by unfold c a at hc;linarith
  rw [smooth,step_one he h1,step_one he hc,step_one he (by linarith),mul_one,mul_one,mul_one,
    ← factor1,← factor2,← factor3]
  ring

theorem smooth_middle1 {e x : ℝ} (he : 0<e) (he' : e≤ell) (h1 : 1+e≤x) (h2 : x≤c) :
    smooth e x=P1 x := by
  have hL : x≤L-e := by unfold L;linarith
  simp only [smooth,step_one he h1,step_zero he h2,step_zero he hL,mul_one,mul_zero,add_zero]
  rw [← factor1];ring

theorem smooth_middle2 {e x : ℝ} (he : 0<e) (he' : e≤ell) (h1 : c+e≤x) (h2 : x≤L-e) :
    smooth e x=P2 x := by
  have h0 : 1+e≤x := by unfold c a at h1;linarith
  simp only [smooth,step_one he h0,step_one he h1,step_zero he h2,mul_one,mul_zero,add_zero]
  rw [← factor1,← factor2];ring

def clip (e x : ℝ) := if x≤1 then 1 else smooth e x/x^3

theorem clip_actual {e x : ℝ} (he : 0<e) (he' : e≤ell) : x^3*clip e x=smooth e x := by
  unfold clip
  split
  · rw [smooth_left he he' ‹x≤1›,P0,mul_one]
  · have hx : 0<x := by linarith
    field_simp [hx.ne']

theorem clip_smooth {e : ℝ} (he : 0<e) (he' : e≤ell) : ContDiff ℝ ∞ (clip e) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x<1
  · apply ContDiffAt.congr_of_eventuallyEq (f:=fun _ : ℝ=>1) contDiffAt_const
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [clip,hy.le]
  · have hx' : 0<x := by linarith
    have h : ContDiffAt ℝ ∞ (fun y=>smooth e y/y^3) x :=
      (smooth_smooth e).contDiffAt.div ((contDiff_id.pow 3).contDiffAt) (pow_ne_zero _ hx'.ne')
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx'] with y hy
    unfold clip
    split
    · rw [smooth_left he he' ‹y≤1›,P0,div_self (pow_ne_zero _ hy.ne')]
    · rfl

theorem clip_info {e : ℝ} (he : 0<e) (he' : e≤ell) :
    WidePower224.Clip L (clip e) := by
  refine ⟨by norm_num [L,c,a,ell],by norm_num [L,c,a,ell],clip_smooth he he',
    fun x hx=>if_pos hx,?_⟩
  intro x hx
  have h : ¬x≤1 := by unfold L c a ell at hx;linarith
  rw [clip,if_neg h,smooth_right he he' hx,zero_div]


#print axioms clip_info
end EHReflect.Arithmetic.Wide391

noncomputable section
namespace EHReflect.Arithmetic.Wide391
open Set MeasureTheory Filter Topology
open scoped ContDiff
open Quartic91 (corr corrD corrDD corr_deriv corr_deriv2 corr_bounded_on compact_bound step)

theorem R1_smooth : ContDiff ℝ ∞ R1 := by unfold R1;exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const
theorem R2_smooth : ContDiff ℝ ∞ R2 := by unfold R2;exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const
theorem R3_smooth : ContDiff ℝ ∞ R3 := by unfold R3;exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const

theorem smooth_eq_corr {e : ℝ} (he : 0<e) : smooth e = fun x=>P0 x+corr R1 1 e 0 x+corr R2 c e 0 x+corr R3 L e 1 x := by
  funext x
  unfold smooth corr step
  simp only [add_zero]
  rw [show (x-(L-e))/e=(x-L)/e+1 by field_simp [he.ne'];ring]

theorem smooth_d {e : ℝ} (he : 0<e) (x : ℝ) :
    deriv (smooth e) x=p0d x+corrD R1 1 e 0 x+corrD R2 c e 0 x+corrD R3 L e 1 x := by
  rw [smooth_eq_corr he]
  exact ((((P0d x).add (corr_deriv R1_smooth 1 e 0 x)).add (corr_deriv R2_smooth c e 0 x)).add
    (corr_deriv R3_smooth L e 1 x)).deriv

theorem smooth_dd {e : ℝ} (he : 0<e) (x : ℝ) :
    deriv (deriv (smooth e)) x=p0dd x+corrDD R1 1 e 0 x+corrDD R2 c e 0 x+corrDD R3 L e 1 x := by
  rw [show deriv (smooth e)=fun x=>p0d x+corrD R1 1 e 0 x+corrD R2 c e 0 x+corrD R3 L e 1 x from funext (smooth_d he)]
  exact ((((P0dd x).add (corr_deriv2 R1_smooth 1 e 0 x)).add (corr_deriv2 R2_smooth c e 0 x)).add
    (corr_deriv2 R3_smooth L e 1 x)).deriv

theorem smooth_bounded : ∃ B,0≤B ∧ ∀ e,0<e → e≤1 → ∀ x∈Icc (0:ℝ) L,
    |deriv (smooth e) x|≤B ∧ |deriv (deriv (smooth e)) x|≤B := by
  obtain ⟨B1,h1,h1'⟩ := corr_bounded_on (U:=L) R1_smooth (c:=1) (o:=0) le_rfl zero_le_one
  obtain ⟨B2,h2,h2'⟩ := corr_bounded_on (U:=L) R2_smooth (c:=c) (o:=0) le_rfl zero_le_one
  obtain ⟨B3,h3,h3'⟩ := corr_bounded_on (U:=L) R3_smooth (c:=L) (o:=1) zero_le_one le_rfl
  obtain ⟨A,hA,hA'⟩ := compact_bound (continuous_iff_continuousAt.mpr fun x=>(P0dd x).continuousAt) 0 L
  have hp : Continuous p0dd := continuous_const.mul (continuous_id.pow 1)
  obtain ⟨C,hC,hC'⟩ := compact_bound hp 0 L
  refine ⟨A+C+B1+B2+B3,by positivity,fun e he he' x hx=>?_⟩
  rw [smooth_d he,smooth_dd he]
  constructor
  · exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
       (add_le_add ((abs_add_le _ _).trans (add_le_add (hA' _ hx) (h1' e he he' x hx).1)) (h2' e he he' x hx).1))
       (h3' e he he' x hx).1)).trans (by linarith)
  · exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
       (add_le_add ((abs_add_le _ _).trans (add_le_add (hC' _ hx) (h1' e he he' x hx).2)) (h2' e he he' x hx).2))
       (h3' e he he' x hx).2)).trans (by linarith)

#print axioms smooth_bounded
end EHReflect.Arithmetic.Wide391

noncomputable section
namespace EHReflect.Arithmetic.Wide391
open Set MeasureTheory Filter Topology
open scoped ContDiff Interval
open intervalIntegral

open Quartic91 (eq_derivs energy_eq_open energy_subinterval energy_band)

theorem energy_sum_bound {F G0 G1 G2 : ℝ→ℝ} {e B : ℝ}
    (he : 0<e) (he' : e≤a/3)
    (hc : Continuous F) (h0c : Continuous G0) (h1c : Continuous G1) (h2c : Continuous G2)
    (hbound : ∀ x∈Icc (0:ℝ) L,|F x|≤B)
    (h0 : ∀ x∈Ioo (0:ℝ) 1,F x=G0 x)
    (h1 : ∀ x∈Ioo (1+e) c,F x=G1 x)
    (h2 : ∀ x∈Ioo (c+e) (L-e),F x=G2 x) :
    (∫ x in (0:ℝ)..L,(F x)^2)≤
      (∫ x in (0:ℝ)..1,(G0 x)^2)+(∫ x in (1:ℝ)..c,(G1 x)^2)+(∫ x in c..L,(G2 x)^2)+3*e*B^2 := by
  have hr0 : 0≤(1:ℝ) := zero_le_one
  have hr1 : (1:ℝ)≤1+e := by linarith
  have hr2 : 1+e≤c := by unfold c a at *;linarith
  have hr3 : c≤c+e := by linarith
  have hr4 : c+e≤L-e := by unfold L c a ell at *;linarith
  have hr5 : L-e≤L := by linarith
  have ha := hc.pow 2
  have hx0 := intervalIntegral.integral_add_adjacent_intervals (ha.intervalIntegrable (μ:=volume) 0 1) (ha.intervalIntegrable (μ:=volume) 1 (1+e))
  have hx1 := intervalIntegral.integral_add_adjacent_intervals (ha.intervalIntegrable (μ:=volume) 0 (1+e)) (ha.intervalIntegrable (μ:=volume) (1+e) c)
  have hx2 := intervalIntegral.integral_add_adjacent_intervals (ha.intervalIntegrable (μ:=volume) 0 c) (ha.intervalIntegrable (μ:=volume) c (c+e))
  have hx3 := intervalIntegral.integral_add_adjacent_intervals (ha.intervalIntegrable (μ:=volume) 0 (c+e)) (ha.intervalIntegrable (μ:=volume) (c+e) (L-e))
  have hx4 := intervalIntegral.integral_add_adjacent_intervals (ha.intervalIntegrable (μ:=volume) 0 (L-e)) (ha.intervalIntegrable (μ:=volume) (L-e) L)
  have hp0 := energy_eq_open hr0 h0
  have hp1 := energy_eq_open hr2 h1
  have hp2 := energy_eq_open hr4 h2
  have hq1 := (energy_eq_open hr2 h1).le.trans (energy_subinterval h1c hr1 hr2 le_rfl)
  have hq2 := (energy_eq_open hr4 h2).le.trans (energy_subinterval h2c hr3 hr4 hr5)
  have hb0 := energy_band hc hr1 (fun x hx=>hbound x ⟨hr0.trans hx.1,hx.2.trans (hr2.trans (hr3.trans (hr4.trans hr5)))⟩)
  have hb1 := energy_band hc hr3 (fun x hx=>hbound x ⟨(hr0.trans (hr1.trans hr2)).trans hx.1,hx.2.trans (hr4.trans hr5)⟩)
  have hb2 := energy_band hc hr5 (fun x hx=>hbound x ⟨(hr0.trans (hr1.trans (hr2.trans (hr3.trans hr4)))).trans hx.1,hx.2⟩)
  linarith only [hx0,hx1,hx2,hx3,hx4,hp0,hq1,hq2,hb0,hb1,hb2]

theorem smooth_energy_exists :
    ∃ e,0<e ∧ e≤ell ∧
    (∫ x in (0:ℝ)..L,(deriv (smooth e) x)^2)<(398/100:ℝ) ∧
    (∫ x in (0:ℝ)..L,(deriv (deriv (smooth e)) x)^2)<(382/10:ℝ) := by
  obtain ⟨B,hB,hbound⟩ := smooth_bounded
  let S1 := (∫ x in (0:ℝ)..1,(p0d x)^2)+(∫ x in (1:ℝ)..c,(p1d x)^2)+(∫ x in c..L,(p2d x)^2)
  let S2 := (∫ x in (0:ℝ)..1,(p0dd x)^2)+(∫ x in (1:ℝ)..c,(p1dd x)^2)+(∫ x in c..L,(p2dd x)^2)
  have h1 : S1<(398/100:ℝ) := raw_E1
  have h2 : S2<(382/10:ℝ) := raw_E2
  let e := min (a/3) (min ((398/100-S1)/(6*(B^2+1))) ((382/10-S2)/(6*(B^2+1))))
  have he : 0<e := lt_min (by norm_num [a,ell]) (lt_min (div_pos (sub_pos.mpr h1) (by positivity)) (div_pos (sub_pos.mpr h2) (by positivity)))
  have hel : e≤a/3 := min_le_left _ _
  have hel' : e≤ell := hel.trans (by norm_num [a,ell])
  have he1 : e≤1 := hel.trans (by norm_num [a,ell])
  have hb := hbound e he he1
  have hC := smooth_smooth e
  have hD := (contDiff_infty_iff_deriv.mp hC).2
  have hDD := (contDiff_infty_iff_deriv.mp hD).2
  have hp0 : ∀ x∈Ioo (0:ℝ) 1,deriv (smooth e) x=p0d x ∧ deriv (deriv (smooth e)) x=p0dd x := by
    intro x hx
    have hh := eq_derivs (F:=smooth e) (G:=P0) (fun t ht=>smooth_left he hel' ht.2.le) hx
    rwa [show deriv P0=p0d from funext (fun t=>(P0d t).deriv),(P0dd x).deriv] at hh
  have hp1 : ∀ x∈Ioo (1+e) c,deriv (smooth e) x=p1d x ∧ deriv (deriv (smooth e)) x=p1dd x := by
    intro x hx
    have hh := eq_derivs (F:=smooth e) (G:=P1) (fun t ht=>smooth_middle1 he hel' ht.1.le ht.2.le) hx
    rwa [show deriv P1=p1d from funext (fun t=>(P1d t).deriv),(P1dd x).deriv] at hh
  have hp2 : ∀ x∈Ioo (c+e) (L-e),deriv (smooth e) x=p2d x ∧ deriv (deriv (smooth e)) x=p2dd x := by
    intro x hx
    have hh := eq_derivs (F:=smooth e) (G:=P2) (fun t ht=>smooth_middle2 he hel' ht.1.le ht.2.le) hx
    rwa [show deriv P2=p2d from funext (fun t=>(P2d t).deriv),(P2dd x).deriv] at hh
  have hI1 := energy_sum_bound he hel hD.continuous
    (continuous_iff_continuousAt.mpr fun x=>(P0dd x).continuousAt)
    (continuous_iff_continuousAt.mpr fun x=>(P1dd x).continuousAt)
    (continuous_iff_continuousAt.mpr fun x=>(P2dd x).continuousAt)
    (fun x hx=>(hb x hx).1) (fun x hx=>(hp0 x hx).1) (fun x hx=>(hp1 x hx).1) (fun x hx=>(hp2 x hx).1)
  have hh0 : Continuous p0dd := continuous_const.mul (continuous_id.pow 1)
  have hh1 : Continuous p1dd := (continuous_const.mul (continuous_const.sub ((continuous_id.sub continuous_const).div_const _))).div_const _
  have hh2 : Continuous p2dd := (continuous_const.mul (continuous_const.add (continuous_const.mul ((continuous_id.sub continuous_const).div_const _)))).div_const _
  have hI2 := energy_sum_bound he hel hDD.continuous hh0 hh1 hh2
    (fun x hx=>(hb x hx).2) (fun x hx=>(hp0 x hx).2) (fun x hx=>(hp1 x hx).2) (fun x hx=>(hp2 x hx).2)
  have heq1 : e≤(398/100-S1)/(6*(B^2+1)) := (min_le_right _ _).trans (min_le_left _ _)
  have heq2 : e≤(382/10-S2)/(6*(B^2+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hn := mul_nonneg he.le (sq_nonneg B)
  have h₁ := (le_div_iff₀ (show 0<6*(B^2+1) by positivity)).mp heq1
  have h₂ := (le_div_iff₀ (show 0<6*(B^2+1) by positivity)).mp heq2
  have hcost : 3*e*B^2<e*(6*(B^2+1)) := by
    calc
      3*e*B^2 = 3*(e*B^2) := by ring
      _ ≤ 6*(e*B^2) := mul_le_mul_of_nonneg_right (by norm_num) hn
      _ < 6*(e*B^2)+6*e := lt_add_of_pos_right _ (by positivity)
      _ = _ := by ring
  have ht1 := hcost.trans_le h₁
  have ht2 := hcost.trans_le h₂
  change _≤S1+3*e*B^2 at hI1
  change _≤S2+3*e*B^2 at hI2
  exact ⟨e,he,hel',hI1.trans_lt (by simpa only [add_comm S1] using (lt_sub_iff_add_lt.mp ht1)),
    hI2.trans_lt (by simpa only [add_comm S2] using (lt_sub_iff_add_lt.mp ht2))⟩

#print axioms smooth_energy_exists
end EHReflect.Arithmetic.Wide391

noncomputable section
namespace EHReflect.Arithmetic.Wide391
open Short Limit Filter Topology MeasureTheory Set
open scoped ContDiff Interval
open DirectMark224
open Quartic91 (deriv_const_right)

def physical (e h x : ℝ) := smooth e (x/h)

theorem physical_smooth (e h : ℝ) : ContDiff ℝ ∞ (physical e h) :=
  (smooth_smooth e).comp (contDiff_id.div_const _)

theorem physical_deriv (e h x : ℝ) : deriv (physical e h) x=deriv (smooth e) (x/h)/h := by
  have hC := smooth_smooth e
  have hh := (hC.differentiable (by simp) _).hasDerivAt.comp x ((hasDerivAt_id x).div_const h)
  convert hh.deriv using 1 <;> simp [physical,Function.comp_def,div_eq_mul_inv]

theorem physical_dd (e h x : ℝ) : deriv (deriv (physical e h)) x=deriv (deriv (smooth e)) (x/h)/h^2 := by
  rw [show deriv (physical e h)=fun x=>deriv (smooth e) (x/h)/h from funext (physical_deriv e h)]
  have hC := (contDiff_infty_iff_deriv.mp (smooth_smooth e)).2
  have hh := ((hC.differentiable (by simp) _).hasDerivAt.comp x ((hasDerivAt_id x).div_const h)).div_const h
  convert hh.deriv using 1 <;> simp [Function.comp_def,div_eq_mul_inv] <;> ring

theorem physical_support {e h : ℝ} (he : 0<e) (he' : e≤ell) (hh : 0<h) :
    ∀ x,L*h≤x → physical e h x=0 := fun x hx=>smooth_right he he' ((le_div_iff₀ hh).mpr hx)

theorem smooth_d_zero {e x : ℝ} (he : 0<e) (he' : e≤ell) (hx : L<x) :
    deriv (smooth e) x=0 := deriv_const_right hx (fun t ht=>smooth_right he he' ht.le)

theorem smooth_dd_zero {e x : ℝ} (he : 0<e) (he' : e≤ell) (hx : L<x) :
    deriv (deriv (smooth e)) x=0 := deriv_const_right hx (fun t ht=>smooth_d_zero he he' ht)

theorem zero_tail {F : ℝ→ℝ} (h : ∀ x,L<x → F x=0) {z : ℝ} (hz : L≤z) :
    (∫ x in L..z,(F x)^2)=0 := by
  rw [intervalIntegral.integral_of_le hz]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  rw [h _ hx.1];simp

theorem physical_energy1 {e h : ℝ} (he : 0<e) (he' : e≤ell) (hh : 0<h) (hr : L*h≤1) :
    energy497 (physical e h)=(∫ x in (0:ℝ)..L,(deriv (smooth e) x)^2)/h := by
  unfold energy497
  simp_rw [physical_deriv,div_pow,div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const]
  change (∫ x in (0:ℝ)..1,(deriv (smooth e) (x/h))^2)*(h^2)⁻¹=_
  rw [intervalIntegral.integral_comp_div (f:=fun x=>(deriv (smooth e) x)^2) hh.ne']
  simp only [zero_div,one_div,smul_eq_mul]
  have hz := (le_div_iff₀ hh).mpr hr
  have hC := (contDiff_infty_iff_deriv.mp (smooth_smooth e)).2.continuous.pow 2
  have hA := intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable (μ:=volume) 0 L) (hC.intervalIntegrable (μ:=volume) L (1/h))
  rw [zero_tail (fun _ hx=>smooth_d_zero he he' hx) hz,add_zero] at hA
  rw [one_div] at hA
  rw [← hA]
  field_simp [hh.ne'];ring

theorem physical_energy2 {e h : ℝ} (he : 0<e) (he' : e≤ell) (hh : 0<h) (hr : L*h≤1) :
    cumulative (deriv (deriv (physical e h))) 1=(∫ x in (0:ℝ)..L,(deriv (deriv (smooth e)) x)^2)/h^3 := by
  unfold cumulative
  simp_rw [physical_dd,div_pow,div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const]
  change (∫ x in (0:ℝ)..1,(deriv (deriv (smooth e)) (x/h))^2)*((h^2)^2)⁻¹=_
  rw [intervalIntegral.integral_comp_div (f:=fun x=>(deriv (deriv (smooth e)) x)^2) hh.ne']
  simp only [zero_div,one_div,smul_eq_mul]
  have hz := (le_div_iff₀ hh).mpr hr
  have hC := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (smooth_smooth e)).2).2.continuous.pow 2
  have hA := intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable (μ:=volume) 0 L) (hC.intervalIntegrable (μ:=volume) L (1/h))
  rw [zero_tail (fun _ hx=>smooth_dd_zero he he' hx) hz,add_zero] at hA
  rw [one_div] at hA
  rw [← hA]
  field_simp [hh.ne'];ring

theorem physical_exists {h : ℝ} (hh : 0<h) (hr : L*h≤1) :
    ∃ e B,0<e ∧ e≤ell ∧ WidePower224.Clip L (clip e) ∧
      ContDiff ℝ ∞ (physical e h) ∧ SmoothCost 8 B (physical e h) ∧ Ends (physical e h) ∧
      (∀ x,L*h<x → physical e h x=0) ∧
      energy497 (physical e h)≤(398/100)/h ∧ cumulative (deriv (deriv (physical e h))) 1≤(382/10)/h^3 := by
  obtain ⟨e,he,he',hE1,hE2⟩ := smooth_energy_exists
  have hc := physical_smooth e h
  have hs := physical_support he he' hh
  have hends : Ends (physical e h) := fun x hx=>hs _ (hr.trans hx)
  obtain ⟨B,hB⟩ := Four.smooth_cost (b:=1) hc (fun x hx=>hends _ hx.le) 8
  refine ⟨e,B,he,he',clip_info he he',hc,hB,hends,fun x hx=>hs _ hx.le,?_,?_⟩
  · rw [physical_energy1 he he' hh hr];exact div_le_div_of_nonneg_right hE1.le hh.le
  · rw [physical_energy2 he he' hh hr];exact div_le_div_of_nonneg_right hE2.le (by positivity)

#print axioms physical_exists
end EHReflect.Arithmetic.Wide391

noncomputable section
namespace EHReflect.Arithmetic.Wide391
open Short Limit Filter Topology MeasureTheory Moments Finset
open DirectMark224

def truePay (F : ℝ→ℝ) (X : ℕ) (b : ℝ) (g : Parts→ℝ) : Payoff :=
  fun x T Z=>g (topUp x)*(completed (Real.log X) 3 T*GenericShield224.shieldAt F X b Z)
def idealPay (F : ℝ→ℝ) (X : ℕ) (b : ℝ) (g : Parts→ℝ) : Payoff :=
  fun x T Z=>g (topUp x)*(sieve (Real.log X) (complete 3 (1-x.sum)) T*GenericShield224.shieldAt F X b Z)
theorem shifted_actual {e h : ℝ} (he : 0<e) (he' : e≤ell) (hh : 0<h)
    (X : ℕ) {T : ℕ} (ht : Squarefree T) (y : ℝ) :
    |sieve (Real.log X) (complete 3 y) T-sieve (Real.log X) (WidePower224.short 3 h y (clip e)) T|=
      h^3*|sieve (Real.log X) (slide (physical e h) (y-part (Real.log X) T)) T| := by
  rw [WidePower224.shifted_abs (clip_info he he') X 3 ht y hh]
  congr 2
  unfold weightAt
  congr 1
  funext x
  have hL : 0<L := by norm_num [L,c,a,ell]
  have hs : L*(x/(L*h)+(y-part (Real.log X) T)/(L*h))=(x+(y-part (Real.log X) T))/h := by
    field_simp [hh.ne',hL.ne'];ring
  rw [rescale,slide,WidePower224.reverse,hs,clip_actual he he']
  rfl

theorem clamp_row {F : ℝ→ℝ} {o : Mode} {X k : ℕ} {b h : ℝ} {g : Parts→ℝ}
    (ho : o.Allowed) (hh : 0<h) (hn : ∀ t,0≤g t)
    (hs : ∀ x,(g∘topUp) x≠0 → 2*h<1-x.sum)
    (hl : 0<Real.log X) (hg : Real.log 3/Real.log X≤h) :
    Clamped (drift h X) (o.charge X k (truePay F X b g)) (o.charge X k (idealPay F X b g)) := by
  apply ho.charge_clamp
  intro x T Z hx ht _
  by_cases he : (g∘topUp) x=0
  · change g (topUp x)=0 at he
    simp only [Clamped,truePay,idealPay,he,zero_mul,mul_zero,le_refl,and_self]
  exact (compare_point224 (j:=3) (by simp) hl hh hg (hs x he) hx ht).scale (hn _) (GenericShield224.nn F b _ _)

theorem error_row {F : ℝ→ℝ} {o : Mode} {X k : ℕ} {b h e : ℝ} {g : Parts→ℝ}
    (ho : o.Allowed) (hh : 0<h) (he : 0<e) (he' : e≤ell) (hn : ∀ t,0≤g t) :
    |o.charge X k (idealPay F X b g)-
      (WidePower224.test (clip e) F 3 h b g).observed o X k {1}|≤
      h^3*o.charge X k (movePayGeneric F X b (g∘topUp) (physical e h)) := by
  rw [WidePower224.test,Test.plain_charge,← Mode.charge_mul]
  apply ho.charge_error
  intro x T Z _ ht _
  change |g (topUp x)*(sieve (Real.log X) (complete 3 (1-x.sum)) T*GenericShield224.shieldAt F X b Z)-
    g (topUp x)*(sieve (Real.log X) (WidePower224.short 3 h (1-x.sum) (clip e)) T*GenericShield224.shieldAt F X b Z)|≤_
  rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg (hn _),abs_of_nonneg (show 0≤GenericShield224.shieldAt F X b Z from GenericShield224.nn F b (Real.log X) Z),
    shifted_actual he he' hh X ht.sq]
  simp only [movePayGeneric,absPayGeneric,Function.comp_apply]
  exact le_of_eq (by ring)

#print axioms shifted_actual
#print axioms error_row
end EHReflect.Arithmetic.Wide391

noncomputable section
namespace EHReflect.Arithmetic.Wide391
open Short Limit Filter Topology MeasureTheory Moments Finset
open DirectMark224

def w (h : ℝ) := (16/100)*h
def lam0 : ℝ := 8/10
def lam1 (h : ℝ) := (62/10)/(h*Real.sqrt h)
theorem wpos {h : ℝ} (hh : 0<h) : 0<w h := by unfold w;positivity
theorem lam0pos : 0<lam0 := by norm_num [lam0]
theorem lam1pos {h : ℝ} (hh : 0<h) : 0<lam1 h := by unfold lam1;positivity

theorem rate_scaling {h : ℝ} (hh : 0<h) :
    rate (w h) lam0 (lam1 h) ((398/100)/h) ((382/10)/h^3) =
      (3094363/310000)/h := by
  have hs := Real.sqrt_pos.2 hh
  have hsq := Real.sq_sqrt hh.le
  unfold rate w lam1 lam0
  rw [Real.sqrt_mul (by norm_num : 0≤(16/100:ℝ))]
  have hsr : Real.sqrt (16/100:ℝ)=4/10 := by
    rw [show (16/100:ℝ)=(4/10)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [hsr,← hsq,Real.sqrt_sq hs.le]
  field_simp [hs.ne'] <;> ring_nf
  rw [show Real.sqrt h ^ 3=Real.sqrt h*h by rw [pow_succ,hsq,mul_comm]]
  ring

theorem coarse_rate {h : ℝ} (hh : 0<h) :
    (67/10)*rate (w h) lam0 (lam1 h) ((398/100)/h) ((382/10)/h^3)<67/h := by
  rw [rate_scaling hh,← mul_div_assoc]
  exact div_lt_div_of_pos_right (by norm_num) hh

theorem fine_rate {h : ℝ} (hh : 0<h) :
    (27/20)*rate (w h) lam0 (lam1 h) ((398/100)/h) ((382/10)/h^3)<(27/2)/h := by
  rw [rate_scaling hh,← mul_div_assoc]
  exact div_lt_div_of_pos_right (by norm_num) hh

theorem margin {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ} {b δ h C0 A : ℝ} {F : ℝ→ℝ} {o : Mode}
    (hF : GenericShield224.Profile F) (hC : energy497 F<C0)
    (he : EHAt (stride224 δ)) (hδ : 0<δ) (hb : 0<b) (hb' : b≤1)
    (hh : 0<h) (hLh : L*h≤1) (ho : o.Allowed) (hspan : 2*b+o.loss+δ≤h)
    (hRate : C0*rate (w h) lam0 (lam1 h) ((398/100)/h) ((382/10)/h^3) < A/h)
    (k : ℕ) {g : Parts→ℝ} (hc : Continuous g) (hn : ∀ t,0≤g t)
    (hs : ∀ t,firstVal t≤(856/100)*h → g t=0)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ι),GoodBase (S i))
    {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u : Filter ι),
      |o.charge (S i) k (truePay F (S i) b g)-dual k (mainPower 3 (GenericShield224.common u S F b)) g|≤
        A*h^2/b*(∫ t,g t ∂simplex k 1)+eps := by
  have hL : 0<L := by norm_num [L,c,a,ell]
  obtain ⟨e,B,he0,he',hclip,hsm,hcost,hends,hsupp,hE1,hE2⟩ := physical_exists hh hLh
  have hgs : ∀ t,firstVal t≤L*h → g t=0 := by
    intro t ht
    apply hs
    apply ht.trans
    unfold L c a ell;linarith
  obtain ⟨D,p⟩ := WidePower224.domain_exists hL ho hb hb' hδ hh hspan k hc hn hgs
  have hroom : ∀ x : Parts,x.length=k → inBox x → (g∘topUp) x≠0 →
      x.sum+(w h+2*(L*h))+2*b≤1-o.loss-δ := by
    intro x _ _ hx
    have hgt := lt_of_not_ge (mt (hs (topUp x)) hx)
    rw [top_first] at hgt
    unfold w L c a ell
    linarith
  have hclamp : ∀ x,(g∘topUp) x≠0 → 2*h<1-x.sum := by
    intro x hx
    have hgt := lt_of_not_ge (mt (hs (topUp x)) hx)
    rw [top_first] at hgt
    linarith
  let P := ∫ t,g t ∂simplex k 1
  have hPn : 0≤P := integral_nonneg hn
  let C := dual k (mainPower 3 (GenericShield224.common u S F b)) g
  have hP := (top_limit_at_level he k hc p.face).comp hS
  let T := A/h/b*P+eps/(3*h^3)
  have hT : rate (w h) lam0 (lam1 h) ((398/100)/h) ((382/10)/h^3)*((C0)/b*P)<T := by
    have h₁ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hRate).le hb.le) hPn
    have h₂ : 0<eps/(3*h^3) := by positivity
    unfold T
    linarith only [h₁,h₂,show rate (w h) lam0 (lam1 h) ((398/100)/h) ((382/10)/h^3)*(C0/b*P)=
        (C0*rate (w h) lam0 (lam1 h) ((398/100)/h) ((382/10)/h^3))/b*P by ring]
  have hmove := moving_limit_upper_generic hF hC he ho hδ hsm hcost hends hsupp hE1 hE2
    (mul_pos hL hh) (wpos hh) (by unfold w L c a ell;linarith)
    (by unfold w;unfold L c a ell at hLh;linarith) hb hb' lam0pos (lam1pos hh) p.bounded hroom hS hX hP hT
  have hsig := p.signed_limit_at_level hclip hF he hS hX 3
  change Tendsto (fun i=>(WidePower224.test (clip e) F 3 h b g).observed o (S i) k {1}) u (𝓝 C) at hsig
  have hgap := (log_gap_zero.comp hS).eventually (gt_mem_nhds hh)
  have hdrift : Tendsto (fun i=>drift h (S i)*|C|) u (𝓝 0) := by
    have ht := (((log_gap_zero.comp hS).div_const h).const_mul 6).mul_const |C|
    simpa only [zero_div,mul_zero,zero_mul] using ht
  have hsig' := (hsig.sub_const C).abs
  rw [sub_self,abs_zero] at hsig'
  filter_upwards [hmove,hS.eventually window_eventual,hgap,
    hsig'.eventually (gt_mem_nhds (show 0<eps/3 by positivity)),
    hdrift.eventually (gt_mem_nhds (show 0<eps/3 by positivity))]
    with i hm hw hg hsig' hd
  have hcl := clamp_row (F:=F) (k:=k) (b:=b) ho hh hn hclamp hw.log_pos hg.le
  have hdist := hcl.distance (show 0≤drift h (S i) by unfold drift;positivity) C
  have herr := error_row (F:=F) (X:=S i) (k:=k) (b:=b) (g:=g) ho hh he0 he' hn
  have hM := mul_le_mul_of_nonneg_left hm (pow_nonneg hh.le 3)
  have hM' : h^3*T=A*h^2/b*P+eps/3 := by
    unfold T
    field_simp [hh.ne',hb.ne']
    <;> ring
  rw [hM'] at hM
  have htri := abs_sub_le (o.charge (S i) k (idealPay F (S i) b g))
    ((WidePower224.test (clip e) F 3 h b g).observed o (S i) k {1}) C
  change |o.charge (S i) k (truePay F (S i) b g)-C|≤A*h^2/b*P+eps
  linarith only [hdist,htri,herr,hM,hsig',hd]

#print axioms margin
end EHReflect.Arithmetic.Wide391
