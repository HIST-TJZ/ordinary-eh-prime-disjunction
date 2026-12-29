import EHReflect.K91SymEnergyNumeric
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff

theorem symTailMass_le91 {t : ℝ} (ht : t≤symHi91) :
    (∫ a in t..symHi91,symW91 a)≤1 := by
  have hW := (mixWeight_smooth91 symLo91 symHi91).continuous
  by_cases hlo : t≤symLo91
  · have H := cumulative_full91 hW hlo (b:=symHi91) (fun x hx=>mixWeight_zero_left91 hx)
    have hm : cumulative91 symHi91 symW91 symLo91=1 := mixWeight_mass91 symRange91.1
    exact (H.trans hm).le
  · have hl := le_of_not_ge hlo
    have h0 := intervalIntegral.integral_nonneg_of_forall (μ:=volume) hl (mixWeight_nn91 symRange91.1)
    have H := intervalIntegral.integral_add_adjacent_intervals
      (hW.intervalIntegrable (μ:=volume) symLo91 t) (hW.intervalIntegrable (μ:=volume) t symHi91)
    have hm : (∫ a in symLo91..symHi91,symW91 a)=1 := mixWeight_mass91 symRange91.1
    unfold symW91 at hm ⊢
    linarith only [H,h0,hm]

theorem symCum_abs_bound91 {t : ℝ} (ht : t≤symHi91) {g : ℝ→ℝ} (hg : Continuous g)
    {B : ℝ} (hB : 0≤B)
    (h : ∀ a∈Icc t symHi91,|g a|≤B*symW91 a) :
    |cumulative91 symHi91 g t|≤B := by
  unfold cumulative91
  refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
  have hW := (mixWeight_smooth91 symLo91 symHi91).continuous
  have H := intervalIntegral.integral_mono_on ht
    (hg.abs.intervalIntegrable (μ:=volume) _ _)
    ((show Continuous (fun a=>B*symW91 a) from continuous_const.mul hW).intervalIntegrable (μ:=volume) _ _) h
  rw [intervalIntegral.integral_const_mul] at H
  exact H.trans ((mul_le_mul_of_nonneg_left (symTailMass_le91 ht) hB).trans_eq (by ring))

def symEIntegrand191 (t a : ℝ) :=
  -symCoeff191 a-2*symCoeff291 a*(1/2-t)-4*symCoeff491 a*(1/2-t)^3
def symEIntegrand291 (t a : ℝ) :=
  2*symCoeff291 a+12*symCoeff491 a*(1/2-t)^2

theorem symEIntegrand1_cont91 (t : ℝ) : Continuous (symEIntegrand191 t) := by
  unfold symEIntegrand191
  have h1 := symCoeff_smooth91.2.1.continuous
  have h2 := symCoeff_smooth91.2.2.1.continuous
  have h4 := symCoeff_smooth91.2.2.2.continuous
  fun_prop

theorem symEIntegrand2_cont91 (t : ℝ) : Continuous (symEIntegrand291 t) := by
  unfold symEIntegrand291
  have h2 := symCoeff_smooth91.2.2.1.continuous
  have h4 := symCoeff_smooth91.2.2.2.continuous
  fun_prop

theorem symEIntegrand1_formula91 (t a : ℝ) :
    symEIntegrand191 t a=symW91 a*symRaw191 a t := by
  unfold symEIntegrand191 symRaw191 symCoeff191 symCoeff291 symCoeff491
  ring

theorem symEIntegrand2_formula91 (t a : ℝ) :
    symEIntegrand291 t a=symW91 a*symRaw291 a t := by
  unfold symEIntegrand291 symRaw291 symCoeff291 symCoeff491
  ring

theorem symEPrime_cum91 (t : ℝ) : symEPrime91 t=cumulative91 symHi91 (symEIntegrand191 t) t := by
  unfold symEPrime91 cumulative91 symEIntegrand191
  have h1 := symCoeff_smooth91.2.1.continuous
  have h2 := symCoeff_smooth91.2.2.1.continuous
  have h4 := symCoeff_smooth91.2.2.2.continuous
  rw [intervalIntegral.integral_sub (by exact ((h1.neg.sub ((continuous_const.mul h2).mul continuous_const)).intervalIntegrable (μ:=volume) _ _))
    (by exact ((continuous_const.mul h4).mul continuous_const).intervalIntegrable (μ:=volume) _ _),
    intervalIntegral.integral_sub (h1.neg.intervalIntegrable (μ:=volume) _ _) (((continuous_const.mul h2).mul continuous_const).intervalIntegrable (μ:=volume) _ _),
    intervalIntegral.integral_neg,intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]

theorem symEDouble_cum91 (t : ℝ) : symEDouble91 t=cumulative91 symHi91 (symEIntegrand291 t) t := by
  unfold symEDouble91 cumulative91 symEIntegrand291
  have h2 := symCoeff_smooth91.2.2.1.continuous
  have h4 := symCoeff_smooth91.2.2.2.continuous
  rw [intervalIntegral.integral_add ((continuous_const.mul h2).intervalIntegrable (μ:=volume) _ _)
    (((continuous_const.mul h4).mul continuous_const).intervalIntegrable (μ:=volume) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]

theorem symEPrime_bound91 {t : ℝ} (ht : t∈Icc 0 symHi91) :
    |symEPrime91 t|≤|symRef191 t|+3/10^6 := by
  rw [symEPrime_cum91]
  apply symCum_abs_bound91 ht.2 (symEIntegrand1_cont91 _) (by positivity)
  intro a ha
  rw [symEIntegrand1_formula91,abs_mul,abs_of_nonneg (show 0≤symW91 a from mixWeight_nn91 symRange91.1 a)]
  by_cases h : a≤symLo91
  · rw [show symW91 a=0 from mixWeight_zero_left91 h,mul_zero,zero_mul]
  · have H := (symRawPerturb91 ⟨le_of_not_ge h,ha.2⟩ ht).1
    have H' := (abs_sub_le (symRaw191 a t) (symRef191 t) 0).trans
      (add_le_add_right H |symRef191 t-0|)
    simp only [sub_zero] at H'
    have hb : |symRaw191 a t|≤|symRef191 t|+3/10^6 := by linarith only [H']
    exact (mul_le_mul_of_nonneg_left hb (show 0≤symW91 a from mixWeight_nn91 symRange91.1 a)).trans_eq (by ring)

theorem symEDouble_bound91 {t : ℝ} (ht : t∈Icc 0 symHi91) :
    |symEDouble91 t|≤|symRef291 t|+1/10^4 := by
  rw [symEDouble_cum91]
  apply symCum_abs_bound91 ht.2 (symEIntegrand2_cont91 _) (by positivity)
  intro a ha
  rw [symEIntegrand2_formula91,abs_mul,abs_of_nonneg (show 0≤symW91 a from mixWeight_nn91 symRange91.1 a)]
  by_cases h : a≤symLo91
  · rw [show symW91 a=0 from mixWeight_zero_left91 h,mul_zero,zero_mul]
  · have H := (symRawPerturb91 ⟨le_of_not_ge h,ha.2⟩ ht).2
    have H' := (abs_sub_le (symRaw291 a t) (symRef291 t) 0).trans
      (add_le_add_right H |symRef291 t-0|)
    simp only [sub_zero] at H'
    have hb : |symRaw291 a t|≤|symRef291 t|+1/10^4 := by linarith only [H']
    exact (mul_le_mul_of_nonneg_left hb (show 0≤symW91 a from mixWeight_nn91 symRange91.1 a)).trans_eq (by ring)

theorem symEnergy_of_bound91 {F R : ℝ→ℝ} (hf : Continuous F) (hr : Continuous R) {e V C : ℝ}
    (he : 0≤e) (hF : ∀ t∈Icc 0 symHi91, |F t|≤|R t|+e)
    (hz : ∀ t,symHi91<t→F t=0)
    (hV : (∫ t in (0:ℝ)..symHi91,R t^2)≤V)
    (hpay : (101/100)*V+101*e^2*symHi91≤C) :
    (∫ t in (0:ℝ)..1,F t^2)≤C := by
  have hf2 := hf.pow 2
  have hr2 := hr.pow 2
  have hH : 0≤symHi91 ∧ symHi91≤1 := by norm_num [symHi91,symLo91]
  have h0 : ∫ t in symHi91..(1:ℝ),F t^2=0 := by
    rw [intervalIntegral.integral_of_le hH.2]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    rw [hz t ht.1,zero_pow (by decide : 2≠0)]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf2.intervalIntegrable (μ:=volume) 0 symHi91) (hf2.intervalIntegrable (μ:=volume) symHi91 1)
  rw [h0,add_zero] at hsplit
  rw [←hsplit]
  have hmono := intervalIntegral.integral_mono_on hH.1 (hf2.intervalIntegrable (μ:=volume) _ _)
    (((continuous_const.mul hr2).add continuous_const).intervalIntegrable (μ:=volume) _ _)
    (show ∀ t∈Icc 0 symHi91,F t^2≤(101/100)*R t^2+101*e^2 from by
      intro t ht
      have H := pow_le_pow_left₀ (abs_nonneg (F t)) (hF t ht) 2
      rw [sq_abs] at H
      have H2 := sq_nonneg (|R t|/10-10*e)
      nlinarith only [H,H2,sq_abs (R t)])
  rw [intervalIntegral.integral_add ((continuous_const.mul hr2).intervalIntegrable (μ:=volume) _ _)
    (continuous_const.intervalIntegrable (μ:=volume) _ _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at hmono
  simp only [sub_zero,smul_eq_mul] at hmono
  have hV' := mul_le_mul_of_nonneg_left hV (show (0:ℝ)≤101/100 by norm_num)
  exact hmono.trans (by nlinarith only [hV',hpay])

theorem symEnergy1_91 : (∫ t in (0:ℝ)..1,(deriv symE91 t)^2)≤27/10^8 := by
  refine symEnergy_of_bound91 (symE_smooth91.continuous_deriv (by simp))
    (show Continuous symRef191 by unfold symRef191; fun_prop) (e:=3/10^6) (V:=2651/10^10)
    (by norm_num) ?_ (fun t ht=>symE_deriv_zero91 ht) symRefIntegral191 (by norm_num [symHi91,symLo91])
  intro t ht
  rw [symE_deriv_eq91 (lt_of_le_of_lt ht.2 symRange91.2)]
  exact symEPrime_bound91 ht

theorem symEnergy2_91 : (∫ t in (0:ℝ)..1,(deriv (deriv symE91) t)^2)≤18/10^4 := by
  refine symEnergy_of_bound91 (((contDiff_infty_iff_deriv.mp symE_smooth91).2).continuous_deriv (by simp))
    (show Continuous symRef291 by unfold symRef291; fun_prop) (e:=1/10^4) (V:=1764/10^6)
    (by norm_num) ?_ (fun t ht=>symE_deriv2_zero91 ht) symRefIntegral291 (by norm_num [symHi91,symLo91])
  intro t ht
  rw [symE_deriv2_eq91 (lt_of_le_of_lt ht.2 symRange91.2)]
  exact symEDouble_bound91 ht
#print axioms symEnergy1_91
#print axioms symEnergy2_91
end EHReflect
