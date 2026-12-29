import EHReflect.GenericPower224
import EHReflect.BaseBump224
import EHReflect.SmoothJoin91
noncomputable section
namespace EHReflect.Arithmetic.Hybrid91
open Short Limit Filter Topology MeasureTheory Set
open scoped ContDiff Convolution
open Resolution.Base224 (ε ε_pos)
open Resolution.BaseBump224 (κ κ_nn κ_int κ_mass κ_zero κ_compact κ_smooth)

def left : ℝ := 84/100
def right : ℝ := 99/100
def span : ℝ := right-left
def poly (u : ℝ) := 10*u^3-15*u^4+6*u^5
def clipU (x : ℝ) := min 1 (max 0 ((x-left)/span))
def taperRaw (x : ℝ) := 1-poly (clipU x)

theorem span_pos : 0<span := by norm_num [span,right,left]
theorem clipU_range (x : ℝ) : clipU x∈Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
theorem poly_deriv (x : ℝ) : HasDerivAt poly (30*x^2*(1-x)^2) x := by
  convert ((((hasDerivAt_id x).pow 3).const_mul 10).sub (((hasDerivAt_id x).pow 4).const_mul 15)).add
    (((hasDerivAt_id x).pow 5).const_mul 6) using 1 <;> simp [poly] <;> ring
theorem poly_mono : Monotone poly :=
  monotone_of_deriv_nonneg (fun x=>(poly_deriv x).differentiableAt) (fun x=>by rw [(poly_deriv x).deriv];positivity)
theorem poly_zero : poly 0=0 := by norm_num [poly]
theorem poly_one : poly 1=1 := by norm_num [poly]
theorem raw_bounds (x : ℝ) : 0≤taperRaw x ∧ taperRaw x≤1 := by
  have h₁ := poly_mono (clipU_range x).1
  have h₂ := poly_mono (clipU_range x).2
  rw [poly_zero] at h₁
  rw [poly_one] at h₂
  unfold taperRaw
  constructor <;> linarith
theorem raw_cont : Continuous taperRaw := by
  have h : Continuous poly := continuous_iff_continuousAt.mpr fun x=>(poly_deriv x).continuousAt
  exact continuous_const.sub (h.comp (continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))))
theorem raw_one {x : ℝ} (hx : x≤left) : taperRaw x=1 := by
  unfold taperRaw clipU
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) span_pos.le),min_eq_right zero_le_one,poly_zero,sub_zero]
theorem raw_zero {x : ℝ} (hx : right≤x) : taperRaw x=0 := by
  unfold taperRaw clipU
  have h : 1≤(x-left)/span := (one_le_div span_pos).mpr (by unfold span;linarith)
  rw [max_eq_right (zero_le_one.trans h),min_eq_left h,poly_one,sub_self]
theorem raw_mono : Antitone taperRaw := by
  intro x y hxy
  unfold taperRaw
  apply sub_le_sub_left
  apply poly_mono
  unfold clipU
  exact min_le_min_left _ (max_le_max_left _ (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) span_pos.le))

def taper := κ ⋆ taperRaw
theorem taper_smooth : ContDiff ℝ ∞ taper :=
  κ_compact.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) κ_smooth raw_cont.locallyIntegrable
theorem taper_formula (x : ℝ) : taper x=∫ t,κ t*taperRaw (x-t) := rfl
theorem taper_int (x : ℝ) : Integrable (fun t=>κ t*taperRaw (x-t)) := by
  simp_rw [mul_comm (κ _)]
  apply κ_int.bdd_mul
  · exact (raw_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine ⟨1,fun t=>?_⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (raw_bounds _).1]
    exact (raw_bounds _).2
theorem taper_bounds (x : ℝ) : 0≤taper x ∧ taper x≤1 := by
  rw [taper_formula]
  constructor
  · exact integral_nonneg fun t=>mul_nonneg (κ_nn t) (raw_bounds _).1
  · conv_rhs => rw [← κ_mass]
    apply integral_mono (taper_int x) κ_int
    intro t
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (raw_bounds _).2 (κ_nn t)
theorem taper_one {x : ℝ} (hx : x≤left-ε) : taper x=1 := by
  rw [taper_formula,← κ_mass]
  apply congrArg (fun f : ℝ→ℝ=>∫ t,f t)
  funext t
  by_cases ht : ε≤|t|
  · rw [κ_zero ht,zero_mul]
  · have h := abs_lt.mp (lt_of_not_ge ht)
    rw [raw_one (by linarith only [hx,h.1]),mul_one]
theorem taper_zero {x : ℝ} (hx : right+ε≤x) : taper x=0 := by
  rw [taper_formula]
  have h : (fun t=>κ t*taperRaw (x-t))=(fun _=>0) := by
    funext t
    by_cases ht : ε≤|t|
    · rw [κ_zero ht,zero_mul]
    · have h := abs_lt.mp (lt_of_not_ge ht)
      rw [raw_zero (by linarith only [hx,h.2]),mul_zero]
  rw [h,integral_zero]
theorem taper_anti : Antitone taper := by
  intro x y hxy
  rw [taper_formula,taper_formula]
  apply integral_mono (taper_int y) (taper_int x)
  intro t
  exact mul_le_mul_of_nonneg_left (raw_mono (sub_le_sub_right hxy _)) (κ_nn t)

def expG (x : ℝ) := 2*Real.exp (-20*x)-Real.exp (-40*x)

theorem G_smooth : ContDiff ℝ ∞ expG :=
  (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).sub
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
theorem G_zero : expG 0=1 := by simp [expG];norm_num
theorem G_bounds {x : ℝ} (hx : 0≤x) : 0≤expG x ∧ expG x≤1 := by
  have hp := Real.exp_pos (-20*x)
  have hle : Real.exp (-20*x)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have he : Real.exp (-40*x)=Real.exp (-20*x)^2 := by rw [sq,←Real.exp_add];congr 1;ring
  rw [expG,he]
  have hh := mul_nonneg hp.le (show 0≤2-Real.exp (-20*x) by linarith)
  exact ⟨by nlinarith only [hh],by nlinarith only [sq_nonneg (1-Real.exp (-20*x))]⟩
theorem G_deriv (x : ℝ) : HasDerivAt expG (40*(Real.exp (-40*x)-Real.exp (-20*x))) x := by
  have h (c : ℝ) := (Real.hasDerivAt_exp (c*x)).comp x ((hasDerivAt_id x).const_mul c)
  convert (((h (-20)).const_mul 2).sub (h (-40))) using 1 <;> simp [expG,Function.comp_def] <;> ring
theorem G_anti : AntitoneOn expG (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact G_smooth.continuous.continuousOn
  · exact (G_smooth.differentiable (by simp)).differentiableOn
  · intro x hx
    rw [(G_deriv x).deriv]
    have hx' : 0≤x := interior_subset hx
    apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    exact sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))

def negativeCut (x : ℝ) := Real.smoothTransition (x+1)
def profile (x : ℝ) := negativeCut x*taper x*expG x
theorem profile_eq {x : ℝ} (hx : 0≤x) : profile x=taper x*expG x := by
  unfold profile negativeCut
  rw [Real.smoothTransition.one_of_one_le (by linarith),one_mul]
theorem profile_smooth : ContDiff ℝ ∞ profile :=
  ((Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul taper_smooth).mul G_smooth
theorem profile_bounds {x : ℝ} (hx : 0≤x) : 0≤profile x ∧ profile x≤1 := by
  rw [profile_eq hx]
  exact ⟨mul_nonneg (taper_bounds _).1 (G_bounds hx).1,mul_le_one₀ (taper_bounds _).2 (G_bounds hx).1 (G_bounds hx).2⟩
theorem profile_unit : profile 0=1 := by
  rw [profile_eq le_rfl,taper_one (by norm_num [left,ε]),G_zero,one_mul]
theorem profile_ends : Ends profile := by
  intro x hx
  rw [profile_eq (zero_le_one.trans hx),taper_zero (by norm_num [right,ε];linarith),zero_mul]
theorem profile_info : GenericShield224.Profile profile :=
  ⟨profile_smooth,profile_ends,fun x hx=>by rw [abs_of_nonneg (profile_bounds hx).1];exact (profile_bounds hx).2,profile_unit⟩

#print axioms profile_info
end EHReflect.Arithmetic.Hybrid91
