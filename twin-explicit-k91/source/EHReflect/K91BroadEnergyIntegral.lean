import EHReflect.K91BroadKPoint
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff

theorem broadExpSqIntegral91 {a b : ℝ} (hab : a≤b) :
    (∫ t in a..b,broadG91 t^2) ≤ broadG91 a^2/130 := by
  have H : (∫ t in a..b,broadG91 t^2) = -(broadG91 b)^2/130+(broadG91 a)^2/130 := by
    have hp : ∀ t,HasDerivAt (fun t=> -(broadG91 t)^2/130) (broadG91 t^2) t := by
      intro t
      convert (((broadG_deriv91 t).pow 2).neg.div_const 130) using 1 <;> ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hp t)
      ((show Continuous broadG91 by unfold broadG91;fun_prop).pow 2 |>.intervalIntegrable (μ:=volume) a b)]
    ring
  rw [H]
  nlinarith only [sq_nonneg (broadG91 b)]

theorem broadEnergyBound91 {F : ℝ→ℝ} (hF : Continuous F) (n : ℕ) {C M T : ℝ}
    (hC : 0≤C) (hM : 0≤M) (hT : 0≤T)
    (hl : ∀ t∈Icc 0 broadLo91,|F t|≤C*t^n)
    (hm : ∀ t∈Icc broadLo91 broadHi91,|F t|≤M)
    (hh : ∀ t∈Icc broadHi91 1,|F t|≤T*broadG91 t) :
    (∫ t in (0:ℝ)..1,F t^2) ≤
      C^2*broadLo91^(2*n+1)/(2*n+1)+M^2*(broadHi91-broadLo91)+T^2*broadE091^2/130 := by
  have h0 := broadRange91.1.le
  have h1 := broadRange91.2.le
  have h2 : broadHi91≤1 := by norm_num [broadHi91]
  have hF2 := hF.pow 2
  have hG : Continuous broadG91 := by unfold broadG91;fun_prop
  have hL := intervalIntegral.integral_mono_on h0 (hF2.intervalIntegrable (μ:=volume) _ _)
    (((continuous_const.mul (continuous_id.pow (2*n))).intervalIntegrable (μ:=volume) _ _))
    (show ∀ t∈Icc 0 broadLo91,F t^2≤C^2*t^(2*n) from by
      intro t ht
      have H := pow_le_pow_left₀ (abs_nonneg (F t)) (hl t ht) 2
      simpa only [sq_abs,mul_pow,←pow_mul,mul_comm n 2] using H)
  rw [intervalIntegral.integral_const_mul] at hL
  simp only [id_eq] at hL
  rw [integral_pow] at hL
  simp only [zero_pow (show 2*n+1≠0 by omega),sub_zero] at hL
  have hM' := intervalIntegral.integral_mono_on h1 (hF2.intervalIntegrable (μ:=volume) _ _)
    (continuous_const.intervalIntegrable (μ:=volume) _ _)
    (show ∀ t∈Icc broadLo91 broadHi91,F t^2≤M^2 from by
      intro t ht
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (F t)) (hm t ht) 2)
  rw [intervalIntegral.integral_const] at hM'
  simp only [smul_eq_mul] at hM'
  have hH := intervalIntegral.integral_mono_on h2 (hF2.intervalIntegrable (μ:=volume) _ _)
    ((continuous_const.mul (hG.pow 2)).intervalIntegrable (μ:=volume) _ _)
    (show ∀ t∈Icc broadHi91 1,F t^2≤T^2*broadG91 t^2 from by
      intro t ht
      simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg (F t)) (hh t ht) 2)
  rw [intervalIntegral.integral_const_mul] at hH
  have hE := broadG_le91 h1
  have hE2 := pow_le_pow_left₀ (Real.exp_pos _).le hE 2
  have hH' := mul_le_mul_of_nonneg_left ((broadExpSqIntegral91 h2).trans (div_le_div_of_nonneg_right hE2 (by norm_num))) (sq_nonneg T)
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hF2.intervalIntegrable (μ:=volume) 0 broadLo91) (hF2.intervalIntegrable (μ:=volume) broadLo91 broadHi91)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hF2.intervalIntegrable (μ:=volume) 0 broadHi91) (hF2.intervalIntegrable (μ:=volume) broadHi91 1)
  push_cast at hL ⊢
  calc
    _ = ((∫ t in (0:ℝ)..broadLo91,F t^2)+(∫ t in broadLo91..broadHi91,F t^2))+(∫ t in broadHi91..(1:ℝ),F t^2) := by rw [hsplit1,hsplit2]
    _ ≤ C^2*(broadLo91^(2*n+1)/(2*↑n+1))+(broadHi91-broadLo91)*M^2+T^2*(broadE091^2/130) := add_le_add (add_le_add hL hM') (hH.trans hH')
    _ = _ := by ring

theorem broadKsmooth91 : ContDiff ℝ ∞ broadK91 := by
  unfold broadK91
  exact (show ContDiff ℝ ∞ broadG91 by unfold broadG91; exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub broadMixed_smooth91

theorem broadKEnergy1_91 : (∫ t in (0:ℝ)..1,(deriv broadK91 t)^2)≤732/100000 := by
  refine (broadEnergyBound91 (broadKsmooth91.continuous_deriv (by simp)) 5
    (C:=65*broadE091/broadLo91^5) (M:=65*broadE091) (T:=65)
    (by norm_num [broadE091,broadLo91]) (by norm_num [broadE091]) (by norm_num)
    (fun _ ht=>broadKPrime_lo91 ht.1 ht.2) (fun _ ht=>broadKPrime_mid91 ht.1)
    (fun t ht=>by rw [broadKPrime_hi91 ht.1,abs_of_nonpos (by
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos _).le)];ring_nf; exact le_rfl)).trans ?_
  norm_num [broadE091,broadLo91,broadHi91]

theorem broadKEnergy2_91 : (∫ t in (0:ℝ)..1,(deriv (deriv broadK91) t)^2)≤38 := by
  refine (broadEnergyBound91 (((contDiff_infty_iff_deriv.mp broadKsmooth91).2).continuous_deriv (by simp)) 4
    (C:=325*broadE091/broadLo91^5) (M:=4700*broadE091) (T:=65^2)
    (by norm_num [broadE091,broadLo91]) (by norm_num [broadE091]) (by norm_num)
    (fun _ ht=>broadKDouble_lo91 ht.1 ht.2) (fun _ ht=>broadKDouble_mid91 ht.1)
    (fun t ht=>by rw [broadKDouble_hi91 ht.1,abs_of_nonneg (by
      exact mul_nonneg (by norm_num) (Real.exp_pos _).le)])).trans ?_
  norm_num [broadE091,broadLo91,broadHi91]
#print axioms broadKEnergy1_91
#print axioms broadKEnergy2_91
end EHReflect
