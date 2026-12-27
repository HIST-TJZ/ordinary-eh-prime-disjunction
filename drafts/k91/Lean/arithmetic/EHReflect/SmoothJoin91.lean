import EHReflect.QuarticRaw91
noncomputable section
namespace EHReflect.Arithmetic.Quartic91
open Set MeasureTheory Filter Topology
open scoped ContDiff

def step (s e x : ℝ) := Real.smoothTransition ((x-s)/e)
def dstep (s e x : ℝ) := deriv Real.smoothTransition ((x-s)/e)/e
def ddstep (s e x : ℝ) := deriv (deriv Real.smoothTransition) ((x-s)/e)/e^2

theorem step_smooth (s e : ℝ) : ContDiff ℝ ∞ (step s e) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem step_deriv (s e x : ℝ) : HasDerivAt (step s e) (dstep s e x) x := by
  have hC : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h := (hC.differentiable (by simp) _).hasDerivAt.comp x
    (((hasDerivAt_id x).sub_const s).div_const e)
  convert h using 1 <;> simp [step,dstep,Function.comp_def,div_eq_mul_inv]

theorem dstep_deriv (s e x : ℝ) : HasDerivAt (dstep s e) (ddstep s e x) x := by
  have hh := (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2
  have h := ((hh.differentiable (by simp) _).hasDerivAt.comp x
    (((hasDerivAt_id x).sub_const s).div_const e)).div_const e
  convert h using 1 <;> simp [dstep,ddstep,Function.comp_def,div_pow,div_div] <;> ring

theorem step_zero {s e x : ℝ} (he : 0<e) (hx : x≤s) : step s e x=0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) he.le)
theorem step_one {s e x : ℝ} (he : 0<e) (hx : s+e≤x) : step s e x=1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div he).mpr (by linarith))

theorem step_abs (s e x : ℝ) : |step s e x|≤1 := by
  unfold step
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem deriv_const_left {f : ℝ→ℝ} {a x C : ℝ} (hx : x<a)
    (h : ∀ t,t<a → f t=C) : deriv f x=0 := by
  apply HasDerivAt.deriv
  apply (hasDerivAt_const x C).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hx] with t ht
  exact h _ ht

theorem deriv_const_right {f : ℝ→ℝ} {a x C : ℝ} (hx : a<x)
    (h : ∀ t,a<t → f t=C) : deriv f x=0 := by
  apply HasDerivAt.deriv
  apply (hasDerivAt_const x C).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with t ht
  exact h _ ht

theorem sigma_d_left {x : ℝ} (hx : x<0) : deriv Real.smoothTransition x=0 :=
  deriv_const_left hx (fun _ h=>Real.smoothTransition.zero_of_nonpos h.le)
theorem sigma_d_right {x : ℝ} (hx : 1<x) : deriv Real.smoothTransition x=0 :=
  deriv_const_right hx (fun _ h=>Real.smoothTransition.one_of_one_le h.le)
theorem sigma_dd_left {x : ℝ} (hx : x<0) : deriv (deriv Real.smoothTransition) x=0 :=
  deriv_const_left hx (fun _ h=>sigma_d_left h)
theorem sigma_dd_right {x : ℝ} (hx : 1<x) : deriv (deriv Real.smoothTransition) x=0 :=
  deriv_const_right hx (fun _ h=>sigma_d_right h)

theorem compact_bound {F : ℝ→ℝ} (hc : Continuous F) (u v : ℝ) :
    ∃ B,0≤B ∧ ∀ x∈Icc u v,|F x|≤B := by
  have hh : IsCompact ((fun x=>|F x|) '' Icc u v) := isCompact_Icc.image hc.abs
  obtain ⟨B,hB⟩ := hh.bddAbove
  exact ⟨max B 0,le_max_right _ _,fun x hx=>(hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

theorem sigma_bounds : ∃ B,0≤B ∧ ∀ x,|deriv Real.smoothTransition x|≤B ∧
    |deriv (deriv Real.smoothTransition) x|≤B := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 := (contDiff_infty_iff_deriv.mp h).2
  have h2 := (contDiff_infty_iff_deriv.mp h1).2
  obtain ⟨A,hA,hA'⟩ := compact_bound h1.continuous 0 1
  obtain ⟨B,hB,hB'⟩ := compact_bound h2.continuous 0 1
  refine ⟨max A B,le_max_of_le_left hA,fun x=>?_⟩
  rcases lt_or_ge x 0 with hh|hh
  · rw [sigma_d_left hh,sigma_dd_left hh,abs_zero]
    exact ⟨le_max_of_le_left hA,le_max_of_le_right hB⟩
  rcases lt_or_ge 1 x with h|h
  · rw [sigma_d_right h,sigma_dd_right h,abs_zero]
    exact ⟨le_max_of_le_left hA,le_max_of_le_right hB⟩
  exact ⟨(hA' _ ⟨hh,h⟩).trans (le_max_left _ _),(hB' _ ⟨hh,h⟩).trans (le_max_right _ _)⟩

def R1 (x : ℝ) := -x^2+159994*x/3-162409/3
def R2 (x : ℝ) := 48160000*x/3-16254400
def R3 (x : ℝ) := 48440800/3-48320000*x/3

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
  have hr1 : ContDiff ℝ ∞ R1 := by unfold R1; exact ((contDiff_id.pow 2).neg.add ((contDiff_const.mul contDiff_id).div_const _)).sub contDiff_const
  have hr2 : ContDiff ℝ ∞ R2 := by unfold R2;exact ((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const
  have hr3 : ContDiff ℝ ∞ R3 := by unfold R3;exact contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const _)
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

def clip (e x : ℝ) := if x≤1 then 1 else smooth e x/x^4

theorem clip_actual {e x : ℝ} (he : 0<e) (he' : e≤ell) : x^4*clip e x=smooth e x := by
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
    have h : ContDiffAt ℝ ∞ (fun y=>smooth e y/y^4) x :=
      (smooth_smooth e).contDiffAt.div ((contDiff_id.pow 4).contDiffAt) (pow_ne_zero _ hx'.ne')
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
end EHReflect.Arithmetic.Quartic91
