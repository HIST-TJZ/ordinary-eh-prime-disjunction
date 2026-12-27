import EHReflect.K497BandCube
import EHReflect.K497Schedule
import EHReflect.K497Support16
import Mathlib.Data.Complex.ExponentialBounds
noncomputable section
namespace EHReflect.Resolution.K497Tilt
open Support Support16
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff
open K497Integration (b b_pos)
def lam : ℝ := 257/256
def tiltCost (m : ℕ) (u s : ℝ) (F : ℝ→ℝ) :=
  rankTotal m (b*u) s (rankTilt lam) (testFour (rescale b F))
def tiltBand (m : ℕ) (u v s : ℝ) (F : ℝ→ℝ) :=
  bandTotal m (b*u) (b*v) s (rankTilt lam) (testFour (rescale b F))
def grid (n : ℕ) : ℝ := (6/7)^n
def e (n : ℕ) := 16*n+(n+15)/16
def a : ℝ := lam*(1-(6/7)^4)/4
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 3000
theorem lam_pos : 0<lam := by norm_num [lam]
theorem grid_pos (n : ℕ) : 0<grid n := by unfold grid;positivity
theorem grid_one (n : ℕ) : grid n≤1 := by unfold grid;exact pow_le_one₀ (by norm_num) (by norm_num)
theorem grid_succ (n : ℕ) : grid (n+1)=grid n*(6/7) := by simp [grid,pow_succ]
theorem a_nn : 0≤a := by norm_num [a,lam]
theorem tilt_factor : lam*Real.exp ((lam-1)*Real.log (1/b))≤7/5 := by
  have hlog : Real.log (1/b)≤108*(7/10) := by
    rw [show (1/b:ℝ)=2^108 by norm_num [b],Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hlam := Real.log_le_sub_one_of_pos lam_pos
  have hx : Real.log lam + (lam-1)*Real.log (1/b)≤1/3 := by
    unfold lam at hlam ⊢
    linarith only [hlog,hlam]
  have hy : Real.exp (1/3)≤7/5 := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  calc
    _ = Real.exp (Real.log lam + (lam-1)*Real.log (1/b)) := by rw [Real.exp_add,Real.exp_log lam_pos]
    _ ≤ _ := (Real.exp_le_exp.mpr hx).trans hy
theorem rankWeight (n : ℕ) : (n:ℝ)+1≤100*rankTilt lam n := by
  have hlam : 1/257≤Real.log lam := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr lam_pos)
    rw [Real.log_inv] at h
    norm_num [lam] at h ⊢
    linarith
  let x := ((n:ℝ)+1)/257
  have h := Real.add_one_le_exp (x-1)
  have he : x≤Real.exp (x-1) := by linarith
  rw [Real.exp_sub] at he
  have h' := (le_div_iff₀ (Real.exp_pos 1)).mp he
  have h'' : (n:ℝ)+1≤100*Real.exp x := by
    have h0 := Real.exp_one_gt_d9
    unfold x at h'
    nlinarith only [h',h0,show 0≤(n:ℝ)+1 by positivity]
  have hx : x≤((n:ℝ)+1)*Real.log lam := by unfold x; nlinarith only [mul_le_mul_of_nonneg_left hlam (show 0≤(n:ℝ)+1 by positivity)]
  refine h''.trans (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hx).trans_eq ?_) (by norm_num))
  rw [rankTilt,show ((n:ℝ)+1)=((n+1:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log lam_pos]
theorem rankTilt_nn (n : ℕ) : 0≤rankTilt lam n := by unfold rankTilt;exact pow_nonneg lam_pos.le _

theorem tiltCut {u v s : ℝ} (hu : 0<u) (huv : u≤v) (hs : s≤1) (F : ℝ→ℝ) (hF : ProfileTest F) (m : ℕ) :
    tiltCost m u s F=tiltCost m v s F+tiltBand m u v s F :=
  rankTotal_cut (mul_pos b_pos hu) (mul_le_mul_of_nonneg_left huv b_pos.le) hs (Support.scaled b_pos hF).four _ _
theorem tiltBand_nn {u v s : ℝ} (hu : 0<u) (F : ℝ→ℝ) (m : ℕ) : 0≤tiltBand m u v s F := by
  unfold tiltBand bandTotal rankTotal
  exact sum_nonneg fun i _=>mul_nonneg (rankTilt_nn i)
    (natInt_pos (mul_pos b_pos hu) _ _ (indicator_nonneg fun _ _ => testFour_nn _ _))

theorem tiltEstimate {u v s D : ℝ} (hu : 0<u) (huv : u≤v) (hvs : b*v<s) (hs : s≤1)
    {F : ℝ→ℝ} (hF : ProfileTest F) (hD : 0≤D)
    (hnext : ∀ x∈Ioc (b*u) (b*v),∀ j,tiltCost j u (s-x) (quotientStep F (x/b))≤D) (m : ℕ) :
    tiltBand m u v s F≤lam*(v^4-u^4)*D/4 := by
  cases m with
  | zero =>
    simp only [tiltBand,bandTotal,rankTotal,range_zero,sum_empty]
    exact div_nonneg (mul_nonneg (mul_nonneg lam_pos.le (sub_nonneg.mpr (pow_le_pow_left₀ hu.le huv 4))) hD) (by norm_num)
  | succ m =>
    rw [show lam*(v^4-u^4)*D/4=((b*v)^4-(b*u)^4)*(lam*D/b^4)/4 by field_simp [b_pos.ne'];ring]
    apply band_bound_cube (mul_pos b_pos hu) (mul_le_mul_of_nonneg_left huv b_pos.le) hvs hs
      (Support.scaled b_pos hF).four (testFour_nn _) (Q_pow_symm _ _) rankTilt_nn m (by have := lam_pos;have := b_pos; positivity)
    intro x hx
    have hxp := (mul_pos b_pos hu).trans hx.1
    have h₁ : (fun l=>testFour (rescale b F) (x::l)) =
        fun l=>(x/b)^4*testFour (rescale b (quotientStep F (x/b))) l := funext (Support.step b_pos hxp F)
    rw [h₁]
    have he := rankTotal_scale m (b*u) (s-x) lam ((x/b)^4) (rankTilt lam)
      (testFour (rescale b (quotientStep F (x/b))))
    have hW : (fun i=>rankTilt lam (i+1))=fun i=>lam*rankTilt lam i := by
      funext i
      simp [rankTilt,pow_succ,mul_comm]
    rw [hW,he]
    exact (mul_le_mul_of_nonneg_left (hnext x hx m) (mul_nonneg lam_pos.le (pow_nonneg (div_nonneg hxp.le b_pos.le) _))).trans_eq (by field_simp [b_pos.ne'];ring)
#print axioms tilt_factor
#print axioms rankWeight
#print axioms tiltEstimate
end EHReflect.Resolution.K497Tilt
