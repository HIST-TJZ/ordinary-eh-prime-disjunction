import EHReflect.MaskEndpointAbstract91
noncomputable section
namespace EHReflect.MaskFourier91
open MeasureTheory Set Filter Finset EHReflect.Limit
open scoped FourierTransform Complex
set_option maxHeartbeats 200000
theorem smallMeasure_eval_meas {u b : ℝ} (hu : 0<u) (N j : ℕ) {q : Parts→ℝ}
    (hm : Measurable q) (hi : Integrable q (smallMeasure N u b j)) :
    (∫ l,q l ∂smallMeasure N u b j)=smallSum N u b j (q∘scaleList b) := by
  have hphys : Integrable (q∘scaleList b) (smallPhysical N u b j) :=
    (integrable_map_measure hm.aestronglyMeasurable (scaleList_cont b).measurable.aemeasurable).mp hi
  rw [smallMeasure,integral_map (scaleList_cont b).measurable.aemeasurable hm.aestronglyMeasurable,
    smallPhysical,integral_finset_sum_measure,smallSum]
  · exact sum_congr rfl fun n _=>smallRow_eval hu j n _
  · exact integrable_finset_sum_measure.mp hphys

theorem smallEndpoint_mass_abstract {u b : ℝ} (hu : 0<u) (hb : 0<b) (hb' : b<1) (N : ℕ) :
    smallSum N u b 1 (Iprobe∘scaleList b)≤Econst*(5/3)^2 := by
  haveI := smallMeasure_finite (b:=b) hu N 1
  have hL:=smallMeasure_length (b:=b) hu N 1
  rw [←smallMeasure_eval_meas hu N 1 Iprobe_meas (Iprobe_int hL)]
  refine (ensemble_inner (μ:=smallMeasure N u b 1) (N:=N) hL D1_nn (phaseProbe1 hu hb hb' N) D1_int).trans ?_
  have hn : 0≤∫ t,D1 t/W t := integral_nonneg fun t=>div_nonneg (D1_nn t) (W_pos t).le
  refine (pow_le_pow_left₀ hn D1_bound 2).trans_eq ?_
  rw [div_pow,mul_pow,Real.sq_sqrt Econst_pos.le]
  ring

-- All-small terminal case: dependent last digit contributes phase ≤2,
-- reciprocal greatest is ≤n+1 by unit sum. Remaining cube factors exactly smallMeasure rank tag.
def allSmallFunGeneric (H : ℝ→ℝ) (u b : ℝ) (l : Parts) := smallGate b l*(Q (fun x=>H (x/b)) l)^4/max u (greatest l)
theorem allSmall_test_generic {H : ℝ→ℝ} (hcH : Continuous H) {u : ℝ} (hu : 0<u) (b : ℝ) (n : ℕ) : STest n (allSmallFunGeneric H u b) := by
  have hc : Continuous (fun l:Parts=>(Q (fun x=>H (x/b)) l)^4/max u (greatest l)) :=
    ((Q_cont (hcH.comp (continuous_id.div_const b))).pow 4).div
      (continuous_const.max greatest_cont) (fun _=>(hu.trans_le (le_max_left _ _)).ne')
  convert (smallGate_test b n).mul (continuous_STest hc n) using 1
  funext l
  unfold allSmallFunGeneric
  ring

theorem allSmall_symm_generic (H : ℝ→ℝ) (u b : ℝ) : SymmetricTest (allSmallFunGeneric H u b) := by
  intro l k hk
  unfold allSmallFunGeneric smallGate
  rw [greatest_perm hk,Q_perm hk]

theorem sum_le_greatest (l : Parts) : l.sum≤(l.length:ℝ)*greatest l := by
  induction l with
  | nil => simp
  | cons x l ih=>
    simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,greatest]
    have h1:=le_max_left x (greatest l)
    have h2:=mul_le_mul_of_nonneg_left (le_max_right x (greatest l)) (Nat.cast_nonneg l.length : (0:ℝ)≤_)
    nlinarith only [ih,h1,h2]

theorem endpoint_inv {u : ℝ} (hu : 0<u) {l : Parts} (h : l.sum=1) :
    1/max u (greatest l)≤l.length := by
  have hs := sum_le_greatest l
  rw [h] at hs
  apply (div_le_iff₀ (hu.trans_le (le_max_left _ _))).mpr
  exact hs.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))

theorem endpoint_cell_generic {H : ℝ→ℝ} {S : ℝ}
    (hpAll : ∀ l x, (Q H (l++[x]))^4≤16*S^2*Iprobe l)
    {u b : ℝ} (hu : 0<u) (hb : 0<b) (l : Parts) :
    cubeCell u 1 (allSmallFunGeneric H u b) l≤
      16*S^2*(density u l*smallGate b l*tag 1 l*Iprobe (scaleList b l)) := by
  have hRight : 0≤16*S^2*(density u l*smallGate b l*tag 1 l*Iprobe (scaleList b l)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (density_nonneg hu _) (smallGate_nn _ _)) (tag_nn _ _)) (by unfold Iprobe;positivity))
  unfold cubeCell sieveGate
  split
  · next hx =>
    by_cases hg : greatest (finish 1 l)≤b
    · have hg' : greatest l≤b := (greatest_le hb.le).mpr fun x h=>
        (greatest_le hb.le).mp hg x (by simp [finish,h])
      have hsum : (finish 1 l).sum=1 := by simp [finish,List.sum_append]
      have hi:= endpoint_inv hu hsum
      simp only [finish,List.length_append,List.length_singleton] at hi
      have hp:=hpAll (scaleList b l) ((1-l.sum)/b)
      rw [←show scaleList b (finish 1 l)=scaleList b l++[(1-l.sum)/b] by simp [scaleList,finish],Q_scale] at hp
      unfold allSmallFunGeneric smallGate tag
      rw [if_pos hg,if_pos hg',if_neg (by decide : ¬(1:ℕ)=0),if_pos rfl,one_mul,mul_one]
      have hprod:=mul_le_mul hp hi (div_nonneg zero_le_one (hu.trans_le (le_max_left _ _)).le) (by unfold Iprobe;positivity)
      calc
        _=density u l*((Q (fun x=>H (x/b)) (finish 1 l))^4*(1/max u (greatest (finish 1 l)))) := by ring
        _≤_ := (mul_le_mul_of_nonneg_left hprod (density_nonneg hu _)).trans_eq (by push_cast;ring)
    · simp only [allSmallFunGeneric,smallGate,if_neg hg,zero_mul,zero_div,mul_zero]
      exact hRight
  · exact hRight

theorem allSmall_total_generic {H : ℝ→ℝ} {S : ℝ} (hcH : Continuous H)
    (hpAll : ∀ l x, (Q H (l++[x]))^4≤16*S^2*Iprobe l) {u b : ℝ} (hu : 0<u) (hb : 0<b) (hb' : b<1) (N : ℕ) :
    (∑ n∈range N,natInt n u 1 (allSmallFunGeneric H u b))≤16*S^2*(Econst*(5/3)^2) := by
  haveI := smallMeasure_finite (b:=b) hu N 1
  have hi := Iprobe_int (smallMeasure_length (b:=b) hu N 1)
  have hphys : Integrable (Iprobe∘scaleList b) (smallPhysical N u b 1) :=
    (integrable_map_measure Iprobe_meas.aestronglyMeasurable (scaleList_cont b).measurable.aemeasurable).mp hi
  have he (n : ℕ) (hn : n∈range N) : Integrable (fun l=>density u l*smallGate b l*tag 1 l*Iprobe (scaleList b l)) (cube n) := by
    have ht := integrable_finset_sum_measure.mp hphys n hn
    have h := (tilt_integrable (smallDensity_meas u b 1 n) (smallDensity_nn hu 1 n)).mp ht
    convert h.const_mul (n.factorial:ℝ) using 1
    funext l
    unfold smallDensity
    simp only [Function.comp_apply]
    field_simp <;> ring
  calc
    _≤16*S^2*smallSum N u b 1 (Iprobe∘scaleList b) := by
      rw [smallSum,mul_sum]
      refine sum_le_sum fun n hn=>?_
      have hnat := natInt_cube hu zero_le_one le_rfl (allSmall_test_generic hcH hu b (n+1)) (allSmall_symm_generic H u b)
      rw [one_mul] at hnat
      rw [hnat,←mul_div_assoc,←integral_const_mul]
      exact div_le_div_of_nonneg_right (integral_mono (cubeCell_integrable hu le_rfl (allSmall_test_generic hcH hu b (n+1)))
        ((he n hn).const_mul _) (endpoint_cell_generic hpAll hu hb)) (by positivity)
    _≤16*S^2*(Econst*(5/3)^2) := mul_le_mul_of_nonneg_left (smallEndpoint_mass_abstract hu hb hb' N) (by positivity)

#print axioms allSmall_total_generic
end EHReflect.MaskFourier91
