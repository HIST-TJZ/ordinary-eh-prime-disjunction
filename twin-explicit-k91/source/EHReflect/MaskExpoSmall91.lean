import EHReflect.MaskHsmallCases91

-- Source block MaskExpoSmall91 (draft split retained separately)
noncomputable section
namespace EHReflect.MaskFourier91
open MeasureTheory Set Filter Finset intervalIntegral
set_option maxHeartbeats 2000000

def expoAtom (u b x : ℝ) := if x≤b then densityAtom u x*(1-Real.exp (-(40*x/b)))^4 else 0
theorem expoAtom_nn {u : ℝ} (hu : 0<u) (b x : ℝ) : 0≤expoAtom u b x := by
  unfold expoAtom
  split
  · exact mul_nonneg (by simpa [density] using density_nonneg hu [x]) (by positivity)
  · exact le_rfl

theorem expoAtom_test {u b : ℝ} (hu : 0<u) (hb : 0<b) : OneTest (expoAtom u b) := by
  have hc : Continuous (fun x:ℝ=>(1-Real.exp (-(40*x/b)))^4) := by fun_prop
  obtain ⟨B,hB,hg⟩:=(densityAtom_test hu).bd
  refine ⟨Measurable.ite (isClosed_le continuous_id continuous_const).measurableSet
      ((densityAtom_test hu).meas.mul hc.measurable) measurable_const,B,hB,?_⟩
  intro x hx
  unfold expoAtom
  split
  · rw [abs_mul,abs_of_nonneg (show 0≤(1-Real.exp (-(40*x/b)))^4 by positivity)]
    have he : 0≤1-Real.exp (-(40*x/b)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg (by norm_num) hx.1) hb.le)))
    have h1 : (1-Real.exp (-(40*x/b)))^4≤1 := pow_le_one₀ he (by linarith [Real.exp_pos (-(40*x/b))])
    exact (mul_le_mul (hg x hx) h1 (by positivity) hB).trans_eq (mul_one _)
  · simpa

theorem expo_product {b : ℝ} (hb : 0≤b) (u : ℝ) (l : Parts) :
    density u l*smallGate b l*(l.map (fun x=>1-Real.exp (-(40*x/b)))).prod^4=prodG (expoAtom u b) l := by
  rw [gate_prod hb]
  induction l with
  | nil=>simp [density,prodG]
  | cons x l ih=>
    simp only [List.map_cons,List.prod_cons,mul_pow,density_cons,prodG_cons]
    rw [expoAtom,←ih]
    by_cases hx : x≤b <;> simp [hx] <;> ring

theorem expoAtom_point {u b x : ℝ} (hu : 0<u) (hb : 0<b) (hx : 0<x) :
    expoAtom u b x≤(if x≤b then 1/x else 0) := by
  unfold expoAtom
  split
  · have he : 0≤1-Real.exp (-(40*x/b)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg (by norm_num) hx.le) hb.le)))
    have h1 : (1-Real.exp (-(40*x/b)))^4≤1 := pow_le_one₀ he (by linarith [Real.exp_pos (-(40*x/b))])
    have hd : densityAtom u x≤1/x := by
      unfold densityAtom sieveGate
      split
      · exact le_rfl
      · exact div_nonneg zero_le_one hx.le
    exact (mul_le_mul hd h1 (by positivity) (by positivity)).trans_eq (mul_one _)
  · exact le_rfl

theorem expo_atom_moment {u b : ℝ} (hu : 0<u) (hb : 0<b) (hb' : b<1) {j : ℕ} (hj : 0<j) :
    atom j (expoAtom u b)≤b^j/j := by
  let dom := (Ioc (0:ℝ) b).indicator (fun x=>x^(j-1))
  have hdomI : IntegrableOn (fun x:ℝ=>x^(j-1)) (Ioc 0 b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp ((continuous_id.pow (j-1)).intervalIntegrable _ _)
  have hdom : Integrable dom unitMeasure := ((integrable_indicator_iff measurableSet_Ioc).mpr hdomI).integrableOn
  have he : (∫ x,dom x ∂unitMeasure)=b^j/j := by
    unfold dom unitMeasure
    rw [MeasureTheory.integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      show Ioc (0:ℝ) b ∩ Ioo 0 1=Ioc 0 b from inter_eq_left.mpr (fun x hx=>⟨hx.1,hx.2.trans_lt hb'⟩),
      ←intervalIntegral.integral_of_le hb.le,integral_pow]
    rw [Nat.sub_add_cancel (by omega : 1≤j),zero_pow hj.ne',sub_zero]
    have hjc : (1:ℝ)+((j-1:ℕ):ℝ)=(j:ℝ) := by exact_mod_cast (show 1+(j-1)=j by omega)
    push_cast
    rw [add_comm ((j-1:ℕ):ℝ) 1,hjc]
  rw [←he]
  refine integral_mono_ae (atom_test j (expoAtom_test hu hb)).integrable hdom ?_
  unfold unitMeasure
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hp := mul_le_mul_of_nonneg_left (expoAtom_point hu hb hx.1) (pow_nonneg hx.1.le j)
  refine hp.trans_eq ?_
  unfold dom
  by_cases hxb : x≤b
  · rw [if_pos hxb,indicator_of_mem (show x∈Ioc 0 b from ⟨hx.1,hxb⟩)]
    have hjpow : x^j=x^(j-1)*x := by conv_lhs=>rw [show j=(j-1)+1 by omega,pow_succ]
    rw [hjpow]
    field_simp [hx.1.ne']
  · rw [if_neg hxb,indicator_of_not_mem (show x∉Ioc 0 b from fun h=>hxb h.2),mul_zero]

-- J_E ≤ log 40 + 1/4 via splitting at b/40, integral x³ on first band.
theorem expo_J {u b : ℝ} (hu : 0<u) (hb : 0<b) (hb' : b<1) : atom 0 (expoAtom u b)≤Real.log 40+1/4 := by
  let c:=b/40
  have hc : 0<c := by unfold c;positivity
  have hcb : c≤b := by unfold c;linarith
  let lo := (Ioc (0:ℝ) c).indicator (fun x=>(40/b)^4*x^3)
  let hi := (Ioc c b).indicator (fun x=>1/x)
  have hlow : IntegrableOn (fun x:ℝ=>(40/b)^4*x^3) (Ioc 0 c) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le).mp
      (((continuous_const : Continuous (fun _ : ℝ=>(40/b)^4)).mul (continuous_id.pow 3)).intervalIntegrable (μ:=volume) 0 c)
  have hhigh : IntegrableOn (fun x:ℝ=>1/x) (Ioc c b) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hcb).mp
    (intervalIntegrable_one_div (μ:=volume) (f:=id) (by rw [uIcc_of_le hcb]; exact fun x hx=>(hc.trans_le hx.1).ne') continuous_id.continuousOn)
  have hlo : Integrable lo unitMeasure := ((integrable_indicator_iff measurableSet_Ioc).mpr hlow).integrableOn
  have hhi : Integrable hi unitMeasure := ((integrable_indicator_iff measurableSet_Ioc).mpr hhigh).integrableOn
  have he1 : (∫ x,lo x ∂unitMeasure)=1/4 := by
    unfold lo unitMeasure
    rw [MeasureTheory.integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      show Ioc (0:ℝ) c ∩ Ioo 0 1=Ioc 0 c from inter_eq_left.mpr (fun x hx=>⟨hx.1,(hx.2.trans hcb).trans_lt hb'⟩),
      ←intervalIntegral.integral_of_le hc.le,intervalIntegral.integral_const_mul,integral_pow]
    norm_num
    unfold c
    field_simp <;> ring
  have he2 : (∫ x,hi x ∂unitMeasure)=Real.log 40 := by
    unfold hi unitMeasure
    rw [MeasureTheory.integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      show Ioc c b ∩ Ioo 0 1=Ioc c b from inter_eq_left.mpr (fun x hx=>⟨hc.trans hx.1,hx.2.trans_lt hb'⟩),
      ←intervalIntegral.integral_of_le hcb,integral_one_div_of_pos hc hb]
    unfold c
    congr 1
    field_simp
  have hle : atom 0 (expoAtom u b)≤∫ x,lo x+hi x ∂unitMeasure := by
    refine integral_mono_ae (atom_test 0 (expoAtom_test hu hb)).integrable (hlo.add hhi) ?_
    unfold unitMeasure
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp only [pow_zero,one_mul]
    by_cases hxc : x≤c
    · have hxb := hxc.trans hcb
      unfold lo hi expoAtom
      rw [if_pos hxb,indicator_of_mem (show x∈Ioc 0 c from ⟨hx.1,hxc⟩),indicator_of_not_mem (show x∉Ioc c b from fun h=>not_lt_of_ge hxc h.1),add_zero]
      have he : 0≤1-Real.exp (-(40*x/b)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg (by norm_num) hx.1.le) hb.le)))
      have hlin : 1-Real.exp (-(40*x/b))≤40*x/b := by linarith only [Real.add_one_le_exp (-(40*x/b))]
      have hpow := pow_le_pow_left₀ he hlin 4
      have hd : densityAtom u x≤1/x := by
        unfold densityAtom sieveGate
        split
        · exact le_rfl
        · exact div_nonneg zero_le_one hx.1.le
      refine (mul_le_mul hd hpow (pow_nonneg he 4) (div_nonneg zero_le_one hx.1.le)).trans_eq ?_
      field_simp [hx.1.ne'] <;> ring
    · unfold lo hi
      rw [indicator_of_not_mem (show x∉Ioc 0 c from fun h=>hxc h.2),zero_add]
      have hp := expoAtom_point hu hb hx.1
      by_cases hxb : x≤b
      · rw [indicator_of_mem (show x∈Ioc c b from ⟨lt_of_not_ge hxc,hxb⟩)]
        simpa [hxb] using hp
      · rw [indicator_of_not_mem (show x∉Ioc c b from fun h=>hxb h.2)]
        simpa [hxb] using hp
  rw [integral_add hlo hhi,he1,he2] at hle
  linarith

theorem expo_expJ {u b : ℝ} (hu : 0<u) (hb : 0<b) (hb' : b<1) : Real.exp (atom 0 (expoAtom u b))≤60 := by
  refine (Real.exp_le_exp.mpr (expo_J hu hb hb')).trans ?_
  rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<40)]
  have he : (Real.exp (1/4))^4≤(3/2:ℝ)^4 := by
    rw [←Real.exp_nat_mul]
    norm_num
    linarith only [Real.exp_one_lt_d9]
  have he' := le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (by norm_num : (0:ℝ)≤3/2) he
  linarith only [he']

def expoQ (b : ℝ) (l : Parts) := (l.map fun x=>1-Real.exp (-(40*x/b))).prod

theorem expo_small0 {u b : ℝ} (hu : 0<u) (hb : 0<b) (hb' : b<1) (N : ℕ) :
    smallSum N u b 0 (fun l=>(expoQ b l)^4)≤60 := by
  have he : smallSum N u b 0 (fun l=>(expoQ b l)^4)=cubeMass N (expoAtom u b) := by
    unfold smallSum cubeMass
    refine sum_congr rfl fun n _=>?_
    congr 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards with l
    simpa only [expoQ,tag,if_pos rfl,if_true,mul_one] using expo_product hb.le u l
  rw [he]
  exact (cubeMass_le (expoAtom_test hu hb) (expoAtom_nn hu b) N).trans (by simpa only [atom_zero_eq] using expo_expJ hu hb hb')

theorem expo_small2 {u b : ℝ} (hu : 0<u) (hb : 0<b) (hb' : b<1) (N : ℕ) :
    smallSum N u b 3 (fun l=>(expoQ b l)^4)≤90*b^2 := by
  have he : smallSum N u b 3 (fun l=>(expoQ b l)^4)=cubeMoment N 2 (expoAtom u b) := by
    unfold smallSum cubeMoment moment
    refine sum_congr rfl fun n _=>?_
    congr 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards with l
    simp only [tag,show ¬(3:ℕ)=0 by decide,show ¬(3:ℕ)=1 by decide,show ¬(3:ℕ)=2 by decide,if_false]
    rw [←expo_product hb.le u]
    unfold expoQ
    ring
  rw [he]
  have h1 := expo_atom_moment hu hb hb' (j:=1) (by decide)
  have h2 := expo_atom_moment hu hb hb' (j:=2) (by decide)
  norm_num at h1 h2
  have hsq:=pow_le_pow_left₀ (atom_nn (expoAtom_nn hu b) 1) h1 2
  refine (cubeMoment2_le (expoAtom_test hu hb) (expoAtom_nn hu b) N).trans ((mul_le_mul
      (show atom 2 (expoAtom u b)+(atom 1 (expoAtom u b))^2≤(3/2)*b^2 by linarith only [h2,hsq])
      (expo_expJ hu hb hb') (Real.exp_nonneg _) (by positivity)).trans_eq ?_)
  ring

#print axioms expo_J
#print axioms expo_atom_moment
#print axioms expo_small0
#print axioms expo_small2
end EHReflect.MaskFourier91
