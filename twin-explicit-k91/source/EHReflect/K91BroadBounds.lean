import EHReflect.K91BroadEnergyDeriv
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter Topology intervalIntegral Finset
open scoped ContDiff
set_option maxRecDepth 10000

def broadE091 : ℝ := 1112/100000

theorem broadExpCert91 :
    (100000:ℚ)/1112 ≤ ∑ k∈range 25, ((65:ℚ)*(9/130)*(9999/10000))^k/k.factorial := by decide +kernel

theorem broadExpBound91 : broadG91 broadLo91≤broadE091 := by
  have hsum : HasSum (fun k:ℕ=>((65:ℝ)*broadLo91)^k/k.factorial) (Real.exp (65*broadLo91)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ _
  have h := hsum.summable.sum_le_tsum (range 25) (fun k _=>div_nonneg (pow_nonneg (mul_nonneg (by norm_num) broadRange91.1.le) _) (by positivity))
  rw [hsum.tsum_eq] at h
  have hc := (Rat.cast_le (K:=ℝ)).mpr broadExpCert91
  have hc' : (100000:ℝ)/1112 ≤ ∑ k∈range 25, ((65:ℝ)*broadLo91)^k/k.factorial := by
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_mul,Rat.cast_sum,Rat.cast_natCast,broadLo91,mul_assoc] using hc
  unfold broadG91 broadE091
  rw [show -65*broadLo91=-(65*broadLo91) by ring,Real.exp_neg,inv_eq_one_div]
  apply (div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<100000)).mpr
  rw [one_mul]
  nlinarith only [hc'.trans h]

theorem broadG_le91 {t : ℝ} (ht : broadLo91≤t) : broadG91 t≤broadE091 :=
  (Real.exp_le_exp.mpr (by linarith)).trans broadExpBound91

theorem broadTail_range91 (t : ℝ) : 0≤broadTail91 t ∧ broadTail91 t≤1 := by
  by_cases hhi : broadHi91≤t
  · have hz : broadTail91 t=0 := cumulative_zero91 hhi (fun _ h=>mixWeight_zero_right91 h)
    rw [hz]; norm_num
  · have ht := le_of_not_ge hhi
    have hW := (mixWeight_smooth91 broadLo91 broadHi91).continuous
    have h0 := intervalIntegral.integral_nonneg_of_forall (μ:=volume) ht (mixWeight_nn91 broadRange91.2)
    constructor
    · exact h0
    · by_cases hlo : t≤broadLo91
      · have H := cumulative_full91 hW hlo (b:=broadHi91) (fun _ h=>mixWeight_zero_left91 h)
        have hm : cumulative91 broadHi91 broadW91 broadLo91=1 := mixWeight_mass91 broadRange91.2
        exact (H.trans hm).le
      · have hl := le_of_not_ge hlo
        have hh := intervalIntegral.integral_nonneg_of_forall (μ:=volume) hl (mixWeight_nn91 broadRange91.2)
        have H := intervalIntegral.integral_add_adjacent_intervals
          (hW.intervalIntegrable (μ:=volume) broadLo91 t) (hW.intervalIntegrable (μ:=volume) t broadHi91)
        have hm := mixWeight_mass91 broadRange91.2
        unfold broadTail91 cumulative91 broadW91
        linarith only [H,hh,hm]

theorem broadTail_one91 {t : ℝ} (ht : t≤broadLo91) : broadTail91 t=1 := by
  exact (cumulative_full91 (mixWeight_smooth91 broadLo91 broadHi91).continuous ht
    (b:=broadHi91) (fun _ h=>mixWeight_zero_left91 h)).trans (mixWeight_mass91 broadRange91.2)

theorem broadTail_zero91 {t : ℝ} (ht : broadHi91≤t) : broadTail91 t=0 :=
  cumulative_zero91 ht (fun _ h=>mixWeight_zero_right91 h)

theorem broadC6_zero91 {t : ℝ} (ht : broadHi91≤t) : broadC691 t=0 :=
  cumulative_zero91 ht (fun a ha=>by simp [broadCoeff691,broadW91,mixWeight_zero_right91 ha])

theorem broadC6_nn91 {t : ℝ} (ht : 0≤t) : 0≤broadC691 t := by
  by_cases hhi : broadHi91≤t
  · rw [broadC6_zero91 hhi]
  · unfold broadC691 cumulative91
    apply intervalIntegral.integral_nonneg (le_of_not_ge hhi)
    intro a ha
    have hw := mixWeight_nn91 broadRange91.2 a
    unfold broadCoeff691 broadW91
    exact div_nonneg (mul_nonneg (mul_nonneg hw (by norm_num)) (Real.exp_pos _).le)
      (pow_nonneg (ht.trans ha.1) _)

theorem broadC6_bound91 {t : ℝ} (ht : 0≤t) :
    broadC691 t≤((65/6)*broadE091/broadLo91^5)*broadTail91 t := by
  by_cases hhi : broadHi91≤t
  · rw [broadC6_zero91 hhi,broadTail_zero91 hhi,mul_zero]
  · have hW := (mixWeight_smooth91 broadLo91 broadHi91).continuous
    let C : ℝ := (65/6)*broadE091/broadLo91^5
    have H := intervalIntegral.integral_mono_on (le_of_not_ge hhi)
      (broadCoeff_smooth91.2.continuous.intervalIntegrable (μ:=volume) _ _)
      ((show Continuous (fun a=>C*broadW91 a) from continuous_const.mul hW).intervalIntegrable (μ:=volume) _ _)
      (show ∀ a∈Icc t broadHi91,broadCoeff691 a≤C*broadW91 a from by
        intro a ha
        by_cases hl : a≤broadLo91
        · simp [broadCoeff691,broadW91,mixWeight_zero_left91 hl]
        · have hp : 0<a := broadRange91.1.trans (lt_of_not_ge hl)
          have hG := broadG_le91 (le_of_not_ge hl)
          have hpow : broadLo91^5≤a^5 := pow_le_pow_left₀ broadRange91.1.le (le_of_not_ge hl) _
          have hdiv : (65/6)*broadG91 a/a^5≤C := by
            unfold C
            exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by norm_num)) (by positivity)).trans
              (div_le_div_of_nonneg_left (by norm_num [broadE091]) (pow_pos broadRange91.1 _) hpow)
          have h := mul_le_mul_of_nonneg_left hdiv (show 0≤broadW91 a from mixWeight_nn91 broadRange91.2 a)
          unfold broadCoeff691 broadG91 at *
          simpa only [mul_div_assoc,mul_comm,mul_assoc] using h)
    rw [intervalIntegral.integral_const_mul] at H
    exact H

theorem broadC6_point91 {t : ℝ} (ht : 0<t) :
    broadC691 t≤((65/6)*broadG91 t/t^5)*broadTail91 t := by
  by_cases hhi : broadHi91≤t
  · rw [broadC6_zero91 hhi,broadTail_zero91 hhi,mul_zero]
  · have hW := (mixWeight_smooth91 broadLo91 broadHi91).continuous
    let C : ℝ := (65/6)*broadG91 t/t^5
    have H := intervalIntegral.integral_mono_on (le_of_not_ge hhi)
      (broadCoeff_smooth91.2.continuous.intervalIntegrable (μ:=volume) _ _)
      ((show Continuous (fun a=>C*broadW91 a) from continuous_const.mul hW).intervalIntegrable (μ:=volume) _ _)
      (show ∀ a∈Icc t broadHi91,broadCoeff691 a≤C*broadW91 a from by
        intro a ha
        have hp : 0<a := ht.trans_le ha.1
        have hG : broadG91 a≤broadG91 t := Real.exp_le_exp.mpr (by linarith only [ha.1])
        have hpow : t^5≤a^5 := pow_le_pow_left₀ ht.le ha.1 _
        have hdiv : (65/6)*broadG91 a/a^5≤C := by
          unfold C
          exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by norm_num)) (by positivity)).trans
              (div_le_div_of_nonneg_left (by unfold broadG91;positivity) (by positivity) hpow)
        have h := mul_le_mul_of_nonneg_left hdiv (show 0≤broadW91 a from mixWeight_nn91 broadRange91.2 a)
        unfold broadCoeff691 broadG91 at *
        simpa only [mul_div_assoc,mul_comm,mul_assoc] using h)
    rw [intervalIntegral.integral_const_mul] at H
    exact H

theorem broadPrime_bound91 {t : ℝ} (ht : 0≤t) : |broadPrime91 t|≤65*broadG91 t := by
  have hG : 0≤broadG91 t := (Real.exp_pos _).le
  have hW := broadTail_range91 t
  have hC := broadC6_nn91 ht
  unfold broadPrime91
  have hp : 6*broadC691 t*t^5≤65*broadTail91 t*broadG91 t := by
    rcases ht.eq_or_lt with h|h
    · rw [←h]
      simp only [zero_pow (by decide : 5≠0),mul_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (broadTail_range91 0).1) (Real.exp_pos _).le
    · have hc := broadC6_point91 h
      have H := mul_le_mul_of_nonneg_left hc (show 0≤6*t^5 by positivity)
      have he : 6*t^5*(((65/6)*broadG91 t/t^5)*broadTail91 t)=65*broadTail91 t*broadG91 t := by field_simp [h.ne'];ring
      rw [he] at H
      nlinarith only [H]
  rw [abs_of_nonpos (by linarith only [hp])]
  have hn : 0≤6*broadC691 t*t^5 := by positivity
  have hp' := mul_le_mul_of_nonneg_left hW.2 hG
  nlinarith only [hp',hn]

#print axioms broadExpBound91
#print axioms broadC6_point91
#print axioms broadPrime_bound91
end EHReflect
