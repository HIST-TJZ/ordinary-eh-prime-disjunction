import EHReflect.PrimeSets
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed

/-! Concrete small-prime and inclusion-exclusion cutoffs.
The use of two integer square roots avoids rounding in fractional powers. -/
noncomputable section
namespace EHReflect.Short
open Filter Topology

def depth (X : ℕ) : ℕ := Nat.sqrt (Nat.sqrt ⌊Real.log X⌋₊)
def pre (X : ℕ) : ℕ := 2 ^ depth X
def layers (X : ℕ) : ℕ := depth X ^ 2

theorem depth_le (X : ℕ) : (depth X:ℝ)^4 ≤ Real.log X := by
  let n := ⌊Real.log X⌋₊
  have h : (depth X)^4 ≤ n := by
    rw [show 4=2*2 by decide,pow_mul]
    exact (Nat.pow_le_pow_left (Nat.sqrt_le' _) 2).trans (Nat.sqrt_le' _)
  exact (show (depth X:ℝ)^4 ≤ (n:ℝ) by exact_mod_cast h).trans
    (Nat.floor_le (Real.log_natCast_nonneg X))

theorem depth_upper (X : ℕ) : Real.log X < ((depth X:ℝ)+1)^4 := by
  let n := ⌊Real.log X⌋₊
  have h : n < (depth X+1)^4 := by
    rw [show 4=2*2 by decide,pow_mul]
    exact (Nat.lt_succ_sqrt' _).trans_le
      (Nat.pow_le_pow_left (show n.sqrt+1 ≤ (depth X+1)^2 from Nat.lt_succ_sqrt' _) 2)
  exact (Nat.floor_lt (Real.log_natCast_nonneg X)).mp h |>.trans_eq (by push_cast; rfl)

theorem log_top : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem depth_top : Tendsto depth atTop atTop := by
  have hh : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop.mpr fun n => (eventually_ge_atTop (n*n)).mono fun _ h => Nat.le_sqrt.mpr h
  exact hh.comp (hh.comp (tendsto_nat_floor_atTop.comp log_top))

theorem cast_depth_top : Tendsto (fun X => (depth X:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp depth_top

theorem pre_log (X : ℕ) : Real.log (pre X) = depth X * Real.log 2 := by
  rw [pre,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]

theorem pre_log_top : Tendsto (fun X => Real.log (pre X)) atTop atTop := by
  simp_rw [pre_log]
  exact cast_depth_top.atTop_mul_const (Real.log_pos (by norm_num))

theorem pre_pos (X : ℕ) : 0 < pre X := by unfold pre; positivity

theorem pre_saves (a : ℕ) : Tendsto (fun X : ℕ => (Real.log X)^a / pre X) atTop (𝓝 0) := by
  have hz := ((tendsto_pow_const_div_const_pow_of_one_lt (4*a) (by norm_num : (1:ℝ) < 2)).comp depth_top).const_mul ((2:ℝ)^(4*a))
  rw [mul_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun X => div_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _)
    (Nat.cast_nonneg _)) ?_
  filter_upwards [cast_depth_top.eventually (eventually_ge_atTop 1)] with X hX
  have hy : Real.log X ≤ (2*(depth X:ℝ))^4 :=
    (depth_upper _).le.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  dsimp only [Function.comp_apply]
  rw [pre,Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,← mul_pow, pow_mul]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hy _) (by positivity)

theorem budget_scale : Tendsto (fun X => Real.log (pre X)*layers X/Real.log X)
    atTop (𝓝 0) := by
  have hh := (tendsto_const_nhds (x:=Real.log 2)).div_atTop cast_depth_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun X => div_nonneg (mul_nonneg (Real.log_natCast_nonneg _)
      (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)) ?_
  filter_upwards [cast_depth_top.eventually (eventually_gt_atTop 0),
    log_top.eventually (eventually_gt_atTop 0)] with X hk hl
  rw [pre_log,layers,Nat.cast_pow,div_le_div_iff₀ hl hk]
  have h := mul_le_mul_of_nonneg_left (depth_le X) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  convert h using 1
  ring

theorem pre_ratio : Tendsto (fun X => Real.log (pre X)/Real.log X) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds budget_scale
    (Eventually.of_forall fun X => div_nonneg (Real.log_natCast_nonneg _)
      (Real.log_natCast_nonneg _)) ?_
  filter_upwards [depth_top.eventually (eventually_ge_atTop 1)] with X hX
  have h : (1:ℝ) ≤ layers X := by exact_mod_cast (show 1 ≤ layers X from one_le_pow₀ hX)
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (Real.log_natCast_nonneg _) h)
    (Real.log_natCast_nonneg _)

theorem window_eventual : ∀ᶠ X in atTop, Window X (pre X) := by
  filter_upwards [pre_log_top.eventually (eventually_ge_atTop 1),
    pre_ratio.eventually (gt_mem_nhds zero_lt_one), (pre_saves 1).eventually (gt_mem_nhds zero_lt_one),
    log_top.eventually (eventually_gt_atTop 0)] with X hw hr hg hl
  have h : 0 < (pre X:ℝ) := by exact_mod_cast pre_pos X
  have hx := zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg X)).mp hl)
  refine ⟨hw,?_,?_⟩
  · have hh := (Real.log_le_log_iff h hx).mp ((div_lt_one hl).mp hr).le
    exact_mod_cast hh
  · rw [pow_one] at hg
    exact ((div_lt_one h).mp hg).le

#print axioms pre_saves
#print axioms budget_scale
#print axioms window_eventual
end EHReflect.Short
