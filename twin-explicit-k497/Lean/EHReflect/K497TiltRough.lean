import EHReflect.K497TiltBase
noncomputable section
namespace EHReflect.Resolution.K497Tilt
open Support Support16
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff
open K497Integration (b b_pos)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 3000
theorem e_ge (n : ℕ) : (16:ℝ)*lam*n≤e n := by
  unfold e lam
  have hn : n≤16*((n+15)/16) := by omega
  push_cast
  have hh : (n:ℝ)≤16*((n+15)/16:ℕ) := by exact_mod_cast hn
  linarith
theorem e_le (n : ℕ) : e n≤17*n := by unfold e;omega
theorem grid_exp (n : ℕ) :
    Real.exp (16*lam*Real.log (1/grid n))≤(7/6:ℝ)^e n := by
  have hlog : 0≤Real.log (7/6) := Real.log_nonneg (by norm_num)
  have h := mul_le_mul_of_nonneg_right (e_ge n) hlog
  rw [show (1/grid n:ℝ)=(7/6)^n by unfold grid; rw [one_div,← inv_pow];norm_num,
    Real.log_pow,← mul_assoc]
  refine (Real.exp_le_exp.mpr h).trans_eq ?_
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : 0<(7/6:ℝ))]

theorem tiltRough {s B : ℝ} (hs : 1/8≤s) (hs' : s≤1) {F : ℝ→ℝ} {k : ℕ}
    (h : SmoothCost k B F) (he : Ends F) (m n : ℕ) :
    b*tiltCost m (grid n) s F≤202*B^4/(6/7:ℝ)^e n := by
  have hu := grid_pos n
  have hb0 := b_pos
  have hv := grid_one n
  have hb1 : b≤1 := by norm_num [b]
  have hs₀ : 0<s := by linarith
  have hh := mul_pos b_pos hu
  have hb' := mul_le_of_le_one_right b_pos.le hv
  have hp := Support16.price_nn hh hb' hb1
  have hlam := lam_pos
  have ha : s*tiltCost m (grid n) s F≤16*B^4*lam*Real.exp (lam*Support16.price (b*grid n) b) := by
    rw [tiltCost,rankTotal,mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.sum_le_exp_of_nonneg (mul_nonneg hlam.le hp) m) (by positivity : 0≤16*B^4*lam))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [show s*(rankTilt lam i*natInt i (b*grid n) s (testFour (rescale b F))) =
      rankTilt lam i*(s*natInt i (b*grid n) s (testFour (rescale b F))) by ring]
    have hi := mul_le_mul_of_nonneg_left (Support16.rank hh hb' hb1 hs₀.le hs'
      (Support.scaled b_pos h.profile) (fun _ hx=>h.bound _ (div_nonneg hx b_pos.le))
      (fun _ hx=>he _ ((one_le_div b_pos).mpr hx)) i) (rankTilt_nn i)
    refine hi.trans_eq ?_
    unfold rankTilt
    rw [pow_succ,mul_pow]
    ring
  have hprice : lam*Support16.price (b*grid n) b =
    Real.log (1/b)+(lam-1)*Real.log (1/b)+16*lam*Real.log (1/grid n) := by
    rw [Support16.price,show (1/(b*grid n):ℝ)=1/b*(1/grid n) by ring,
      Real.log_mul (by positivity : 1/b≠0) (by positivity : 1/grid n≠0)]
    ring
  rw [hprice,Real.exp_add,Real.exp_add,Real.exp_log (by positivity : 0<1/b)] at ha
  have hfac := mul_le_mul tilt_factor (grid_exp n) (Real.exp_pos _).le (by norm_num : 0≤(7/5:ℝ))
  have heq : 16*B^4*lam*(1/b*Real.exp ((lam-1)*Real.log (1/b))*Real.exp (16*lam*Real.log (1/grid n))) =
    (16*B^4/b)*(lam*Real.exp ((lam-1)*Real.log (1/b))*Real.exp (16*lam*Real.log (1/grid n))) := by ring
  rw [heq] at ha
  have hmain := ha.trans (mul_le_mul_of_nonneg_left hfac (by positivity : 0≤16*B^4/b))
  have hmain' := mul_le_mul_of_nonneg_left hmain b_pos.le
  have he : b*(16*B^4/b*(7/5*(7/6:ℝ)^e n)) = (112/5)*B^4/(6/7:ℝ)^e n := by
    rw [show ((7/6:ℝ)^e n)=1/((6/7:ℝ)^e n) by rw [one_div,← inv_pow];norm_num]
    field_simp [b_pos.ne',show (6/7:ℝ)^e n≠0 by positivity];ring
  rw [he] at hmain'
  have hnn : 0≤tiltCost m (grid n) s F := by
    unfold tiltCost rankTotal
    exact sum_nonneg fun i _=>mul_nonneg (rankTilt_nn i) (natInt_pos hh _ _ (testFour_nn _))
  have hbase := mul_le_mul_of_nonneg_right hs (mul_nonneg b_pos.le hnn)
  have hmain'' : s*(b*tiltCost m (grid n) s F)≤(112/5)*B^4/(6/7:ℝ)^e n := by simpa only [mul_left_comm b s] using hmain'
  have hpay := hbase.trans hmain''
  have hnon : 0≤B^4/(6/7:ℝ)^e n := by positivity
  have hbound : (112/5:ℝ)*(B^4/(6/7:ℝ)^e n)≤(202/8)*(B^4/(6/7:ℝ)^e n) := mul_le_mul_of_nonneg_right (by norm_num) hnon
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<1/8)
  exact hpay.trans ((show (112/5)*B^4/(6/7:ℝ)^e n ≤ 1/8*(202*B^4/(6/7:ℝ)^e n) from by convert hbound using 1 <;> ring))

#print axioms e_ge
#print axioms tiltRough
end EHReflect.Resolution.K497Tilt
