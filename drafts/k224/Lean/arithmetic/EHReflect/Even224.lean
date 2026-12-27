import EHReflect.BaseBump224

noncomputable section
namespace EHReflect.Resolution.Even224
open Set MeasureTheory Filter Topology Short Limit Arithmetic
open scoped ContDiff Convolution
open Base224 (raw_cont raw_bounds raw_even raw_zero raw_inner raw_compact cube_mono ε ε_pos)
open BaseBump224 (κ κ_nn κ_int κ_mass κ_zero κ_even κ_compact κ_smooth)
def conv := (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Base224.raw)

def profile (x : ℝ) := conv ((1+ε)*x)/conv 0

theorem conv_smooth : ContDiff ℝ ∞ conv := by
  unfold conv
  apply HasCompactSupport.contDiff_convolution_left
  · exact κ_compact
  · exact κ_smooth
  · exact raw_cont.locallyIntegrable

theorem profile_smooth : ContDiff ℝ ∞ profile :=
  (conv_smooth.comp (contDiff_const.mul contDiff_id)).div_const _

theorem conv_formula (x : ℝ) : conv x=∫ t, κ t*Base224.raw (x-t) := by
  rfl

theorem conv_int (x : ℝ) : Integrable (fun t => κ t*Base224.raw (x-t)) := by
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
  have he : (fun t => κ t*Base224.raw (x-t))=(fun _ => 0) := by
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
  change (1-ε^2)^3*κ t≤κ t*Base224.raw (0-t)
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


theorem conv_even (x : ℝ) : conv (-x)=conv x := by
  rw [conv_formula,conv_formula,← integral_neg_eq_self (fun t => κ t*Base224.raw (-x-t))]
  congr 1
  funext t
  rw [κ_even]
  congr 1
  rw [show -x - -t = -(x-t) by ring,raw_even]

theorem profile_even (x : ℝ) : profile (-x)=profile x := by
  unfold profile
  rw [mul_neg,conv_even]

#print axioms profile_smooth
#print axioms conv0_lower
#print axioms profile_even
#print axioms profile_cost
end EHReflect.Resolution.Even224
