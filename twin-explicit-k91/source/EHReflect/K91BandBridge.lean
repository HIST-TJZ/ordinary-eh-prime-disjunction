import PositiveBridge
noncomputable section
namespace EHReflect.Resolution.ABudget
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Moments Moments.Completion
open scoped ContDiff
set_option maxRecDepth 4096
set_option maxHeartbeats 0

def branchBand91 (a : Parts→ℝ) (d : ℝ) : ℝ :=
  ∫ x in d..2*d, branch 0 a [1-x,x]

theorem one_sided_switch91 {a : Parts → ℝ} {M C b d : ℝ} (ha : AllTests a) (hs : SymmetricTest a)
    (hp : Almost (fun t => 0≤a t)) (hb : 0<b) (hb1 : b≤1/2) (hC : 0≤C)
    (hd : 0<d) (hd1 : d≤1/256)
    (he : Almost (fun t => |error (signed M a) t|≤C))
    (h₂ : Almost (fun t => |error (error (signed M a)) t|≤C*b)) :
    2*M*switchWindow d-switchMoment a d ≤ d*(C*b*(2+Real.log (1/b))) + 2*branchBand91 a d := by
  have hu : 2*d≤1 := by linarith
  have hd' : d≤2*d := by linarith
  have hbase := rank2_deficit_upper ha hs hp hb hC he h₂
  have hbr := branchAlmost hp 1
  have hAE := simplex_pair_ae le_rfl (ae_bring (le_refl 1) zero_le_one le_rfl hbase)
  have hAEb := simplex_pair_ae le_rfl (ae_bring (le_refl 1) zero_le_one le_rfl hbr)
  have hsub : Ioo d (2*d)⊆Ioo (0:ℝ) 1 := Ioo_subset_Ioo hd.le hu
  have hpoint : (fun x => (2*M-a [x,1-x])*(1-2*x))≤ᵐ[volume.restrict (Ioo d (2*d))]
      (fun x => C*b*(2+Real.log (1/b))+2*branch 0 a [1-x,x]) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hAE,
      ae_restrict_of_ae_restrict_of_subset hsub hAEb,ae_restrict_mem measurableSet_Ioo] with x hx hb' hxmem
    have hy : b≤1-x := by linarith only [hb1,hxmem.2,hd1]
    have h := hx (by simpa [bring,firstVal] using hy)
    simp only [bring,firstVal,List.getD_cons_zero,List.tail_cons,List.getD_cons_succ,skip_next,skipAt] at h hb'
    have hs' := hs [1-x,x] [x,1-x] (List.Perm.swap x (1-x) [])
    rw [hs'] at h
    have hnn : 0≤C*b*(2+Real.log (1/b))+2*branch 0 a [1-x,x] := by
      have hlog := Real.log_nonneg ((one_le_div hb).mpr (by linarith : b≤1))
      positivity
    by_cases ht : 0≤2*M-a [x,1-x]
    · exact (mul_le_mul_of_nonneg_left (show 1-2*x≤(1-x)^2 by nlinarith [sq_nonneg x]) ht).trans (by simpa [mul_comm] using h)
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht) (by linarith only [hxmem.2,hd1])).trans hnn
  obtain ⟨h₁,hbrI,h₃,hbrM⟩ := branch_patch ha hp hd hu
  have hconst : IntervalIntegrable (fun x : ℝ => 2*M*(1-2*x)) volume d (2*d) :=
    (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id'))).intervalIntegrable _ _
  have hm := switchMoment_int ha hd hu
  have hleft : IntervalIntegrable (fun x => (2*M-a [x,1-x])*(1-2*x)) volume d (2*d) := by
    convert hconst.sub hm using 1
    funext x;ring
  have hright : IntervalIntegrable (fun x => C*b*(2+Real.log (1/b))+2*branch 0 a [1-x,x]) volume d (2*d) :=
    intervalIntegrable_const.add (hbrI.const_mul 2)
  have hint := setIntegral_mono_ae_restrict (hleft.1.mono_set Ioo_subset_Ioc_self) (hright.1.mono_set Ioo_subset_Ioc_self) hpoint
  rw [int_Ioo hd',int_Ioo hd'] at hint
  have hleftEq : (∫ x in d..2*d,(2*M-a [x,1-x])*(1-2*x)) = 2*M*switchWindow d-switchMoment a d := by
    have heq : (fun x => (2*M-a [x,1-x])*(1-2*x)) = fun x => 2*M*(1-2*x)-a [x,1-x]*(1-2*x) := funext fun x => by ring
    rw [heq,intervalIntegral.integral_sub hconst hm,intervalIntegral.integral_const_mul,← switchWindow_eq]
    rfl
  have hrightEq : (∫ x in d..2*d,C*b*(2+Real.log (1/b))+2*branch 0 a [1-x,x]) =
      d*(C*b*(2+Real.log (1/b)))+2*(∫ x in d..2*d,branch 0 a [1-x,x]) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hbrI.const_mul 2),intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,smul_eq_mul]
    ring
  rw [hleftEq,hrightEq] at hint
  exact hint

theorem bridgePositive91 {a c : Parts → ℝ} {M A b d : ℝ}
    (hb : 0<b) (hb1 : b≤1/2) (hd : 0<d) (hd1 : d≤1/256) (hA : 0≤A)
    (ha : Completion a M b 0 A) (hs : c [1]*switchWindow d=switchMoment a d) :
    2*M-c [1] ≤ (256/253)*forwardBudget A*b*(2+Real.log (1/b)) +
      2*branchBand91 a d/switchWindow d := by
  obtain ⟨h₁,h₂⟩ := forwardSharperGeneric hb hA ha
  have h := one_sided_switch91 ha.basic ha.symm ha.positive hb hb1 (forwardBudget_nn hA) hd hd1 h₁ h₂
  rw [← hs] at h
  have hJ := (switchWindow_bounds hd (by linarith only [hd1])).1
  have hJlower : (253/256:ℝ)*d≤switchWindow d := by
    unfold switchWindow
    nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hd1)]
  have hlog := Real.log_nonneg ((one_le_div hb).mpr (by linarith : b≤1))
  have hC : 0≤forwardBudget A := forwardBudget_nn hA
  have hE : 0≤(256/253:ℝ)*forwardBudget A*b*(2+Real.log (1/b)) := by positivity
  apply le_of_mul_le_mul_right _ hJ
  rw [add_mul,div_mul_cancel₀ _ hJ.ne']
  have hh := mul_le_mul_of_nonneg_left hJlower hE
  have he : (256/253:ℝ)*forwardBudget A*b*(2+Real.log (1/b))*((253/256:ℝ)*d)=d*(forwardBudget A*b*(2+Real.log (1/b))) := by ring
  rw [he] at hh
  nlinarith only [h,hh]



#print axioms one_sided_switch91
#print axioms bridgePositive91
end EHReflect.Resolution.ABudget
