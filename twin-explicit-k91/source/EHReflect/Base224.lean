import EHReflect.Sharp224
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

noncomputable section
namespace EHReflect.Resolution.Base224
open Set MeasureTheory Filter Topology Short Limit Arithmetic
open scoped ContDiff Convolution

def raw (x : ℝ) := max 0 ((1-x^2)^3)

def ε : ℝ := 1/1024

theorem ε_pos : 0<ε := by norm_num [ε]

theorem raw_cont : Continuous raw :=
  continuous_const.max ((continuous_const.sub (continuous_id.pow 2)).pow 3)

theorem raw_even (x : ℝ) : raw (-x)=raw x := by
  unfold raw
  congr 1
  ring

theorem cube_mono {a b : ℝ} (h : a≤b) : a^3≤b^3 := by
  have hh : 0≤a^2+a*b+b^2 := by nlinarith [sq_nonneg (a+b),sq_nonneg a,sq_nonneg b]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) hh]

theorem raw_bounds (x : ℝ) : 0≤raw x ∧ raw x≤1 := by
  unfold raw
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  calc
    (1-x^2)^3 ≤ (1:ℝ)^3 := cube_mono (by nlinarith)
    _ = 1 := by norm_num

theorem raw_zero {x : ℝ} (h : 1≤|x|) : raw x=0 := by
  unfold raw
  apply max_eq_left
  have hx : 1≤x^2 := by
    rw [← sq_abs x]
    nlinarith only [h, sq_nonneg (|x|-1)]
  have h₀ : 1-x^2≤0 := by linarith
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg h₀ (sq_nonneg (1-x^2))]

theorem raw_antitone : AntitoneOn raw (Ici 0) := by
  intro x hx y hy hxy
  change 0≤x at hx
  change 0≤y at hy
  unfold raw
  apply max_le_max le_rfl
  apply cube_mono
  nlinarith only [hx,hy,hxy,mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx hy)]

theorem raw_inner {x : ℝ} (h : |x|<1) : raw x=(1-x^2)^3 := by
  unfold raw
  apply max_eq_right
  have hh : x^2≤1 := by
    rw [← sq_abs x]
    nlinarith only [h,abs_nonneg x,mul_nonneg (sub_nonneg.mpr h.le) (add_nonneg zero_le_one (abs_nonneg x))]
  exact pow_nonneg (sub_nonneg.mpr hh) _

theorem raw_compact : HasCompactSupport raw := by
  apply HasCompactSupport.intro (K:=Icc (-1:ℝ) 1) isCompact_Icc
  intro x hx
  apply raw_zero
  by_contra! hh
  exact hx (by exact ⟨(abs_lt.mp hh).1.le,(abs_lt.mp hh).2.le⟩)

def bump : ContDiffBump (0:ℝ) :=
  ⟨ε/2,ε,by linarith [ε_pos],by linarith [ε_pos]⟩

def κ := bump.normed volume

def conv := (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] raw)

def profile (x : ℝ) := conv ((1+ε)*x)/conv 0

theorem conv_smooth : ContDiff ℝ ∞ conv := by
  unfold conv κ
  apply HasCompactSupport.contDiff_convolution_left
  · exact bump.hasCompactSupport_normed (μ:=volume)
  · exact bump.contDiff_normed (μ:=volume)
  · exact raw_cont.locallyIntegrable

theorem profile_smooth : ContDiff ℝ ∞ profile :=
  (conv_smooth.comp (contDiff_const.mul contDiff_id)).div_const _

theorem κ_nn (x : ℝ) : 0≤κ x := bump.nonneg_normed (μ:=volume) x
theorem κ_int : Integrable κ := bump.integrable_normed (μ:=volume)
theorem κ_mass : ∫ x,κ x=1 := bump.integral_normed (μ:=volume)
theorem κ_zero {x : ℝ} (h : ε≤|x|) : κ x=0 := by
  by_contra hn
  have hh : x∈Function.support κ := hn
  change x∈Function.support (bump.normed volume) at hh
  rw [bump.support_normed_eq] at hh
  have ha : |x|<ε := by simpa [Metric.mem_ball,Real.dist_eq,bump] using hh
  exact not_lt_of_ge h ha

theorem conv_formula (x : ℝ) : conv x=∫ t, κ t*raw (x-t) := by
  rfl

theorem conv_int (x : ℝ) : Integrable (fun t => κ t*raw (x-t)) := by
  simp_rw [mul_comm (κ _)]
  apply κ_int.bdd_mul
  · exact (raw_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine ⟨1,fun t => ?_⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (raw_bounds _).1]
    exact (raw_bounds _).2

theorem conv_nonneg (x : ℝ) : 0≤conv x := by
  rw [conv_formula]
  exact integral_nonneg fun t => mul_nonneg (κ_nn t) (raw_bounds _).1

theorem conv_le_one (x : ℝ) : conv x≤1 := by
  rw [conv_formula,← κ_mass]
  apply integral_mono (conv_int x) κ_int
  intro t
  simpa using mul_le_mul_of_nonneg_left (raw_bounds (x-t)).2 (κ_nn t)

theorem conv_zero {x : ℝ} (h : 1+ε≤|x|) : conv x=0 := by
  rw [conv_formula]
  have he : (fun t => κ t*raw (x-t))=(fun _ => 0) := by
    funext t
    by_cases ht : ε≤|t|
    · rw [κ_zero ht,zero_mul]
    · have hx : 1≤|x-t| := by
        have h' := abs_sub_abs_le_abs_sub x t
        linarith only [h,h',lt_of_not_ge ht]
      rw [raw_zero hx,mul_zero]
  rw [he,integral_zero]

theorem conv0_lower : (1-ε^2)^3≤conv 0 := by
  rw [conv_formula]
  have e : (∫ x, (1-ε^2)^3*κ x)=(1-ε^2)^3 := by rw [integral_const_mul,κ_mass,mul_one]
  rw [← e]
  apply integral_mono (κ_int.const_mul _) (conv_int 0)
  intro t
  change (1-ε^2)^3*κ t≤κ t*raw (0-t)
  rw [zero_sub,raw_even,mul_comm ((1-ε^2)^3)]
  by_cases h : ε≤|t|
  · rw [κ_zero h,zero_mul,zero_mul]
  · apply mul_le_mul_of_nonneg_left _ (κ_nn t)
    have ht : |t|<ε := lt_of_not_ge h
    have he : ε<1 := by norm_num [ε]
    rw [raw_inner (ht.trans he)]
    apply cube_mono
    have hh : t^2≤ε^2 := by
      rw [← sq_abs t]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht.le) (add_nonneg ε_pos.le (abs_nonneg t))]
    linarith

theorem conv0_pos : 0<conv 0 := by
  have h := conv0_lower
  norm_num [ε] at h
  linarith

theorem profile_zero : profile 0=1 := by
  unfold profile
  rw [mul_zero,div_self conv0_pos.ne']

theorem profile_ends : Ends profile := by
  intro x hx
  unfold profile
  rw [conv_zero,zero_div]
  rw [abs_of_nonneg (mul_nonneg (by linarith [ε_pos]) (by linarith))]
  nlinarith only [mul_le_mul_of_nonneg_left hx (show 0≤1+ε by linarith [ε_pos])]

theorem profile_cost (k : ℕ) : ∃ B, SmoothCost k B profile :=
  Four.smooth_cost (b:=1) profile_smooth (fun x hx => profile_ends x hx.le) k

#print axioms raw_compact
#print axioms profile_smooth
#print axioms profile_cost
#print axioms conv0_lower
end EHReflect.Resolution.Base224
