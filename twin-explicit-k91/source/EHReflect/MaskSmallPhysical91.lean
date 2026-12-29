import EHReflect.Reference
import EHReflect.Unweight
import EHReflect.CubeBasic
import EHReflect.MaskEnsemble91
import EHReflect.MaskSmallAux91

-- Source block MaskSmallMeasure91 (draft split retained separately)
noncomputable section
namespace EHReflect.MaskFourier91
open MeasureTheory Filter Set Finset Limit
open scoped Classical
set_option maxHeartbeats 1000000

def scaleList (b : ℝ) (l : Parts) := l.map (fun x=>x/b)
theorem scaleList_cont (b : ℝ) : Continuous (scaleList b) := by
  apply parts_cont_chart continuous_id (fun _ a=>scaleList b a)
  intro a ha
  induction a with
  | nil => exact continuous_const
  | cons g a ih =>
    rw [List.forall_mem_cons] at ha
    simp only [scaleList,List.map_cons]
    exact List.continuous_cons.comp ((ha.1.div_const b).prodMk (ih ha.2))

def smallGate (b : ℝ) (l : Parts) : ℝ := if greatest l≤b then 1 else 0
theorem smallGate_nn (b : ℝ) (l : Parts) : 0≤smallGate b l := by unfold smallGate;split <;> norm_num
theorem smallGate_test (b : ℝ) (n : ℕ) : STest n (smallGate b) := by
  refine ⟨Measurable.ite (isClosed_le greatest_cont continuous_const).measurableSet measurable_const measurable_const,1,by norm_num,?_⟩
  intro l _ _
  unfold smallGate
  split <;> norm_num

def tag (j : ℕ) (l : Parts) : ℝ :=
  if j=0 then 1 else if j=1 then l.length+1 else if j=2 then max 0 l.sum else (l.sum)^2

theorem tag_nn (j : ℕ) (l : Parts) : 0≤tag j l := by unfold tag;split_ifs <;> positivity
theorem tag_cont (j : ℕ) : Continuous (tag j) := by
  unfold tag
  split
  · exact continuous_const
  split
  · have hc : Continuous (fun n : ℕ=>(n:ℝ)+1) := continuous_of_discreteTopology
    exact hc.comp parts_length
  split
  · exact continuous_const.max List.continuous_sum
  · exact List.continuous_sum.pow _
theorem tag_test (j n : ℕ) : STest n (tag j) := continuous_STest (tag_cont j) n

def smallDensity (u b : ℝ) (j n : ℕ) (l : Parts) := density u l*smallGate b l*tag j l/n.factorial
def smallRow (u b : ℝ) (j n : ℕ) := tilt (cube n) (smallDensity u b j n)
def smallPhysical (N : ℕ) (u b : ℝ) (j : ℕ) := ∑ n∈range N,smallRow u b j n
def smallMeasure (N : ℕ) (u b : ℝ) (j : ℕ) := (smallPhysical N u b j).map (scaleList b)
def smallSum (N : ℕ) (u b : ℝ) (j : ℕ) (q : Parts→ℝ) :=
  ∑ n∈range N,(∫ l,density u l*smallGate b l*tag j l*q l ∂cube n)/n.factorial

theorem smallDensity_nn {u b : ℝ} (hu : 0<u) (j n : ℕ) (l : Parts) : 0≤smallDensity u b j n l :=
  div_nonneg (mul_nonneg (mul_nonneg (density_nonneg hu _) (smallGate_nn _ _)) (tag_nn _ _)) (by positivity)

theorem smallDensity_meas (u b : ℝ) (j n : ℕ) : Measurable (smallDensity u b j n) := by
  unfold smallDensity
  exact (((density_meas u).mul (smallGate_test b n).meas).mul (tag_cont j).measurable).div measurable_const

theorem smallDensity_test {u b : ℝ} (hu : 0<u) (j n : ℕ) : STest n (smallDensity u b j n) := by
  convert (((density_test hu n).mul (smallGate_test b n)).mul (tag_test j n)).mul (STest.const n (1/n.factorial:ℝ)) using 1
  funext l
  unfold smallDensity
  ring

theorem smallRow_int {u b : ℝ} (hu : 0<u) (j n : ℕ) {q : Parts→ℝ} (hc : Continuous q) :
    Integrable q (smallRow u b j n) := by
  apply (tilt_integrable (smallDensity_meas u b j n) (smallDensity_nn hu j n)).mpr
  exact ((smallDensity_test hu j n).mul (continuous_STest hc n)).cube_integrable

theorem smallRow_eval {u b : ℝ} (hu : 0<u) (j n : ℕ) (q : Parts→ℝ) :
    (∫ l,q l ∂smallRow u b j n)=(∫ l,density u l*smallGate b l*tag j l*q l ∂cube n)/n.factorial := by
  rw [smallRow,integral_tilt (smallDensity_meas u b j n) (smallDensity_nn hu j n),←integral_div]
  apply integral_congr_ae
  filter_upwards with l
  unfold smallDensity
  ring

theorem smallPhysical_int {u b : ℝ} (hu : 0<u) (N j : ℕ) {q : Parts→ℝ} (hc : Continuous q) :
    Integrable q (smallPhysical N u b j) :=
  integrable_finset_sum_measure.mpr fun n _=>smallRow_int hu j n hc

theorem smallPhysical_eval {u b : ℝ} (hu : 0<u) (N j : ℕ) {q : Parts→ℝ} (hc : Continuous q) :
    (∫ l,q l ∂smallPhysical N u b j)=smallSum N u b j q := by
  rw [smallPhysical,integral_finset_sum_measure (fun n _=>smallRow_int hu j n hc),smallSum]
  exact sum_congr rfl fun n _=>smallRow_eval hu j n q

theorem smallPhysical_finite {u b : ℝ} (hu : 0<u) (N j : ℕ) : IsFiniteMeasure (smallPhysical N u b j) :=
  (integrable_const_iff_isFiniteMeasure (one_ne_zero: (1:ℝ)≠0)).mp (smallPhysical_int hu N j continuous_const)

theorem smallMeasure_finite {u b : ℝ} (hu : 0<u) (N j : ℕ) : IsFiniteMeasure (smallMeasure N u b j) := by
  haveI := smallPhysical_finite (b:=b) hu N j
  exact Measure.isFiniteMeasure_map _ _

theorem smallMeasure_eval {u b : ℝ} (hu : 0<u) (N j : ℕ) {q : Parts→ℝ} (hc : Continuous q) :
    (∫ l,q l ∂smallMeasure N u b j)=smallSum N u b j (q∘scaleList b) := by
  rw [smallMeasure,integral_map (scaleList_cont b).measurable.aemeasurable hc.aestronglyMeasurable]
  exact smallPhysical_eval hu N j (hc.comp (scaleList_cont b))

theorem smallRow_length {u b : ℝ} (hu : 0<u) (j n : ℕ) :
    ∀ᵐ l ∂smallRow u b j n,l.length=n := by
  unfold smallRow tilt
  exact (ae_withDensity_iff (smallDensity_meas u b j n).ennreal_ofReal).mpr ((cube_ae n).mono fun l hl _=>hl.1)

theorem smallMeasure_length {u b : ℝ} (hu : 0<u) (N j : ℕ) :
    ∀ᵐ l ∂smallMeasure N u b j,l.length≤N := by
  rw [smallMeasure,ae_map_iff (scaleList_cont b).measurable.aemeasurable (measurableSet_le parts_length.measurable measurable_const)]
  unfold smallPhysical
  have hh (n : ℕ) (hn : n∈range N) : ∀ᵐ l ∂smallRow u b j n,(scaleList b l).length≤N := by
    filter_upwards [smallRow_length (b:=b) hu j n] with l hl
    simp [scaleList,hl,Nat.le_of_lt (mem_range.mp hn)]
  have H (s : Finset ℕ) (hs : s⊆range N) : ∀ᵐ l ∂(∑ n∈s,smallRow u b j n),(scaleList b l).length≤N := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert n s hn ih =>
      rw [sum_insert hn,ae_add_measure_iff]
      exact ⟨hh n (hs (mem_insert_self _ _)),ih (fun k hk=>hs (mem_insert_of_mem hk))⟩
  exact H (range N) (fun _ h=>h)
  
theorem Q_scale (H : ℝ→ℝ) (b : ℝ) (l : Parts) :
    Q H (scaleList b l)=Q (fun x=>H (x/b)) l := by
  have h (l : Parts) (x : ℝ) : diff (scaleList b l) H (x/b)=diff l (fun y=>H (y/b)) x := by
    induction l generalizing x with
    | nil=>rfl
    | cons a l ih=>
      rw [show scaleList b (a::l)=a/b::scaleList b l from rfl,diff_cons,diff_cons]
      rw [ih x,show x/b+a/b=(x+a)/b from (add_div _ _ _).symm,ih (x+a)]
  unfold Q
  simpa using h l 0

#print axioms smallMeasure_eval
#print axioms smallMeasure_length
#print axioms Q_scale
end EHReflect.MaskFourier91

-- Source block MaskPhysicalPhase91 (draft split retained separately)
noncomputable section
namespace EHReflect.MaskFourier91
open MeasureTheory Filter Set Finset Complex
set_option maxHeartbeats 1000000

def physAtom (u b t x : ℝ) := if x≤b then densityAtom u x*‖1-phaseInv (x/b) t‖^4 else 0
theorem physAtom_nn {u : ℝ} (hu : 0<u) (b t x : ℝ) : 0≤physAtom u b t x := by
  unfold physAtom
  split
  · exact mul_nonneg (by simpa [density] using density_nonneg hu [x]) (by positivity)
  · exact le_rfl
theorem physAtom_test {u : ℝ} (hu : 0<u) (b t : ℝ) : OneTest (physAtom u b t) := by
  have hc : Continuous (fun x=>‖1-phaseInv (x/b) t‖^4) := by unfold phaseInv;fun_prop
  obtain ⟨B,hB,hb⟩ := (densityAtom_test hu).bd
  refine ⟨Measurable.ite (isClosed_le continuous_id continuous_const).measurableSet
    ((densityAtom_test hu).meas.mul hc.measurable) measurable_const,B*16,by positivity,?_⟩
  intro x hx
  unfold physAtom
  split
  · rw [abs_mul,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul (hb x hx) (by
      have hh:=pow_le_pow_left₀ (norm_nonneg _) (phase_one_norm (x/b) t) 4
      norm_num at hh
      exact hh) (by positivity) hB
  · simp;positivity

theorem gate_prod {b : ℝ} (hb : 0≤b) (l : Parts) :
    smallGate b l=(l.map (fun x=>if x≤b then (1:ℝ) else 0)).prod := by
  induction l with
  | nil => simp [smallGate,greatest,hb]
  | cons x l ih =>
    unfold smallGate at ih ⊢
    simp only [greatest,max_le_iff,List.map_cons,List.prod_cons]
    rw [←ih]
    by_cases hx : x≤b <;> simp [hx]

theorem physical_prod {b : ℝ} (hb : 0≤b) (u t : ℝ) (l : Parts) :
    density u l*smallGate b l*‖prodPhase (scaleList b l) t‖^4=prodG (physAtom u b t) l := by
  rw [gate_prod hb]
  induction l with
  | nil=>simp [density,prodPhase,prodG,scaleList]
  | cons x l ih=>
    rw [show scaleList b (x::l)=x/b::scaleList b l from rfl]
    simp only [List.map_cons,prodPhase_cons,norm_mul,mul_pow,density_cons,List.prod_cons,prodG_cons]
    rw [physAtom,←ih]
    by_cases hx : x≤b <;> simp [hx] <;> ring

theorem phys_J {u b : ℝ} (hu : 0<u) (hb : 0<b) (hb' : b<1) (t : ℝ) :
    atom 0 (physAtom u b t)≤J (|2*Real.pi*t|) := by
  let T:=|2*Real.pi*t| /b
  have hT : 0≤T := div_nonneg (abs_nonneg _) hb.le
  have hphase (x : ℝ) (hx : 0≤x) : ‖1-phaseInv (x/b) t‖^4=4*(1-Real.cos (T*x))^2 := by
    have hArg : T*x=|2*Real.pi*(x/b)*t| := by
      calc
        T*x=|2*Real.pi*t| * (x/b) := by unfold T;ring
        _=|(2*Real.pi*t)*(x/b)| := by rw [abs_mul (2*Real.pi*t) (x/b),abs_of_nonneg (div_nonneg hx hb.le)]
        _=_ := by congr 1;ring
    rw [phase_four,hArg,Real.cos_abs]
  have hi := (atom_test 0 (physAtom_test hu b t)).integrable
  let K:=fun x:ℝ=>4*(1-Real.cos x)^2/x
  let dom := (Ioc (0:ℝ) b).indicator (fun x=>T*K (T*x))
  have hKT : IntervalIntegrable K volume 0 (T*b) := by
    simp_rw [K,j_integrand]
    have ha := a_int (show 0≤2*(T*b) by positivity)
    have hscaled : IntervalIntegrable (fun x=>aKernel (2*x)) volume 0 (T*b) := by simpa using ha.comp_mul_left 2
    exact ((a_int (show 0≤T*b by positivity)).const_mul _).sub (hscaled.const_mul _)
  by_cases hz : T=0
  · have ht : |2*Real.pi*t|=0 := by unfold T at hz;exact (div_eq_zero_iff.mp hz).resolve_right hb.ne'
    rw [ht,show J 0=0 by simp [J]]
    unfold atom
    have he : (∫ x,x^0*physAtom u b t x ∂unitMeasure)=0 := by
      rw [←integral_zero ℝ ℝ (μ:=unitMeasure)]
      apply integral_congr_ae
      unfold unitMeasure
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simp only [pow_zero,one_mul]
      unfold physAtom
      split <;> simp [hphase x hx.1.le,hz]
    rw [he]
  have hTp : 0<T := lt_of_le_of_ne hT (Ne.symm hz)
  have hKS : IntervalIntegrable (fun x=>K (T*x)) volume 0 b := by
    simpa [hTp.ne'] using hKT.comp_mul_left T
  have hin : IntegrableOn (fun x=>T*K (T*x)) (Ioc (0:ℝ) b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp (hKS.const_mul T)
  have hdom : Integrable dom unitMeasure := by
    apply ((integrable_indicator_iff measurableSet_Ioc).2 hin).integrableOn
  have he : (∫ x,dom x ∂unitMeasure)=J (|2*Real.pi*t|) := by
    unfold dom unitMeasure
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      show Ioc (0:ℝ) b ∩ Ioo 0 1=Ioc 0 b from inter_eq_left.mpr (fun x hx=>⟨hx.1,hx.2.trans_lt hb'⟩),
      ←intervalIntegral.integral_of_le hb.le,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (f:=K) hTp.ne']
    unfold J
    rw [mul_zero,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ hTp.ne',one_mul]
    have hscale : T*b=|2*Real.pi*t| := by unfold T;field_simp
    rw [hscale]
  rw [←he]
  refine integral_mono_ae hi hdom ?_
  unfold unitMeasure
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simp only [pow_zero,one_mul]
  unfold physAtom dom
  by_cases hxb : x≤b
  · rw [if_pos hxb,indicator_of_mem (show x∈Ioc 0 b from ⟨hx.1,hxb⟩),hphase x hx.1.le]
    have hde : densityAtom u x≤1/x := by
      unfold densityAtom sieveGate
      split
      · exact le_rfl
      · exact div_nonneg zero_le_one hx.1.le
    refine (mul_le_mul_of_nonneg_right hde (by positivity)).trans_eq ?_
    unfold K
    field_simp [hTp.ne',hx.1.ne']
    ring
  · rw [if_neg hxb,indicator_of_not_mem (show x∉Ioc 0 b from fun h=>hxb h.2)]
    
theorem phys_moment {u b : ℝ} (hu : 0<u) (hb : 0<b) (hb' : b<1) (t : ℝ) {j : ℕ} (hj : 0<j) :
    atom j (physAtom u b t)≤16*b^j/j := by
  let dom := (Ioc (0:ℝ) b).indicator (fun x=>16*x^(j-1))
  have hdomI : IntegrableOn (fun x:ℝ=>16*x^(j-1)) (Ioc 0 b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp ((continuous_const.mul (continuous_id.pow (j-1))).intervalIntegrable _ _)
  have hdom : Integrable dom unitMeasure := ((integrable_indicator_iff measurableSet_Ioc).mpr hdomI).integrableOn
  have he : (∫ x,dom x ∂unitMeasure)=16*b^j/j := by
    unfold dom unitMeasure
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      show Ioc (0:ℝ) b ∩ Ioo 0 1=Ioc 0 b from inter_eq_left.mpr (fun x hx=>⟨hx.1,hx.2.trans_lt hb'⟩),
      ←intervalIntegral.integral_of_le hb.le,intervalIntegral.integral_const_mul,integral_pow]
    rw [Nat.sub_add_cancel (by omega : 1≤j),zero_pow hj.ne',sub_zero]
    have hjc : (1:ℝ)+((j-1:ℕ):ℝ)=(j:ℝ) := by exact_mod_cast (show 1+(j-1)=j by omega)
    push_cast
    rw [add_comm ((j-1:ℕ):ℝ) 1,hjc]
    ring
  rw [←he]
  refine integral_mono_ae (atom_test j (physAtom_test hu b t)).integrable hdom ?_
  unfold unitMeasure
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  unfold physAtom dom
  by_cases hxb : x≤b
  · rw [if_pos hxb,indicator_of_mem (show x∈Ioc 0 b from ⟨hx.1,hxb⟩)]
    have hde : densityAtom u x≤1/x := by
      unfold densityAtom sieveGate
      split
      · exact le_rfl
      · exact div_nonneg zero_le_one hx.1.le
    have hN := pow_le_pow_left₀ (norm_nonneg _) (phase_one_norm (x/b) t) 4
    norm_num at hN
    have hprod := mul_le_mul hde hN (pow_nonneg (norm_nonneg _) _) (div_nonneg zero_le_one hx.1.le)
    refine (mul_le_mul_of_nonneg_left hprod (pow_nonneg hx.1.le _)).trans_eq ?_
    have hjpow : x^j=x^(j-1)*x := by conv_lhs=>rw [show j=(j-1)+1 by omega,pow_succ]
    rw [hjpow]
    field_simp [hx.1.ne']
    ring
  · rw [if_neg hxb,indicator_of_not_mem (show x∉Ioc 0 b from fun h=>hxb h.2),mul_zero]

#print axioms phys_J
#print axioms phys_moment
end EHReflect.MaskFourier91
