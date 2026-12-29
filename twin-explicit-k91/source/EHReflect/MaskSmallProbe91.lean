import EHReflect.MaskEnvelope91
import EHReflect.MaskSmallPhysical91

-- Source block MaskSmallActual91 (draft split retained separately)
noncomputable section
namespace EHReflect.MaskFourier91
open MeasureTheory Filter Set Finset
open scoped FourierTransform Complex
set_option maxHeartbeats 300000

theorem phaseProbe {u b : ℝ} (hu : 0<u) (hb : 0<b) (N j : ℕ) (t : ℝ) :
    (∫ l,‖prodPhase l t‖^4 ∂smallMeasure N u b j)=
        ∑ n∈range N,(∫ l,tag j l*prodG (physAtom u b t) l ∂cube n)/n.factorial := by
  let q : Parts→ℝ := fun l=>‖prodPhase l t‖^4
  have hq : Continuous q := (prodPhase_cont.comp (continuous_id.prodMk continuous_const)).norm.pow 4
  have he := smallMeasure_eval (u:=u) (b:=b) (q:=q) hu N j hq
  change (∫ l,q l ∂smallMeasure N u b j)=_
  rw [he,smallSum]
  refine sum_congr rfl fun n _=>?_ 
  congr 1
  apply integral_congr_ae
  filter_upwards with l
  dsimp only [Function.comp_apply,q]
  rw [←physical_prod hb.le u t l]
  ring

theorem phaseProbe0 {u b : ℝ} (hu : 0<u) (hb : 0<b) (hb' : b<1) (N : ℕ) (t : ℝ) :
    (∫ l,‖prodPhase l t‖^4 ∂smallMeasure N u b 0)≤(D0 t)^2 := by
  rw [phaseProbe hu hb N 0 t,D0_sq]
  have h := (cubeMass_le (physAtom_test hu b t) (physAtom_nn hu b t) N).trans
    ((Real.exp_le_exp.mpr (by simpa only [atom_zero_eq] using phys_J hu hb hb' t)).trans (expJ_le t))
  simpa [tag,cubeMass] using h

theorem phaseProbe1 {u b : ℝ} (hu : 0<u) (hb : 0<b) (hb' : b<1) (N : ℕ) (t : ℝ) :
    (∫ l,‖prodPhase l t‖^4 ∂smallMeasure N u b 1)≤(D1 t)^2 := by
  rw [phaseProbe hu hb N 1 t,D1,mul_pow,D0_sq]
  have he : (∑ n∈range N,(∫ l,tag 1 l*prodG (physAtom u b t) l ∂cube n)/n.factorial)=cubeRank N (physAtom u b t) := by
    unfold cubeRank
    refine sum_congr rfl fun n _=>?_
    congr 1
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [cube_box n] with l hl
    simp [tag,hl.1]
  rw [he]
  have hp : (∫ x,physAtom u b t x ∂unitMeasure)≤J (|2*Real.pi*t|) := by simpa only [atom_zero_eq] using phys_J hu hb hb' t
  have hr := (add_le_add_left hp 1).trans (rankJ_le t)
  refine (cubeRank_le (physAtom_test hu b t) (physAtom_nn hu b t) N).trans ?_
  have hE := (Real.exp_le_exp.mpr hp).trans (expJ_le t)
  exact (mul_le_mul hr hE (Real.exp_nonneg _) (sq_nonneg _)).trans_eq (by ring)

theorem phaseProbe_mark {u b : ℝ} (hu : 0<u) (hb : 0<b) (hb' : b<1) (N : ℕ) (t : ℝ) (j : ℕ) (hj : j=1∨j=2) :
    (∫ l,‖prodPhase l t‖^4 ∂smallMeasure N u b (j+1))≤
      (if j=1 then 16*b else 264*b^2)*(D0 t)^2 := by
  rw [phaseProbe hu hb N (j+1) t,D0_sq]
  have he : (∑ n∈range N,(∫ l,tag (j+1) l*prodG (physAtom u b t) l ∂cube n)/n.factorial)=cubeMoment N j (physAtom u b t) := by
    unfold cubeMoment moment
    refine sum_congr rfl fun n _=>?_
    congr 1
    apply integral_congr_ae
    filter_upwards [cube_box n] with l hl
    rcases hj with rfl|rfl
    · simp [tag,max_eq_right (sumBound hl.2).1]
    · simp [tag]
  rw [he]
  have hE := (Real.exp_le_exp.mpr (phys_J hu hb hb' t)).trans (expJ_le t)
  rcases hj with rfl|rfl
  · simp only [if_pos rfl]
    refine (cubeMoment1_le (physAtom_test hu b t) (physAtom_nn hu b t) N).trans ?_
    have hm:=phys_moment hu hb hb' t (j:=1) (by decide)
    norm_num at hm
    exact mul_le_mul hm hE (Real.exp_nonneg _) (by positivity)
  · simp only [show ¬(2:ℕ)=1 by decide,if_false]
    refine (cubeMoment2_le (physAtom_test hu b t) (physAtom_nn hu b t) N).trans ?_
    have hm1:=phys_moment hu hb hb' t (j:=1) (by decide)
    have hm2:=phys_moment hu hb hb' t (j:=2) (by decide)
    norm_num at hm1 hm2
    have hsq:=pow_le_pow_left₀ (atom_nn (physAtom_nn hu b t) 1) hm1 2
    exact mul_le_mul (by nlinarith only [hm2,hsq]) hE (Real.exp_nonneg _) (by positivity)


#print axioms phaseProbe
#print axioms phaseProbe0
#print axioms phaseProbe1
#print axioms phaseProbe_mark
end EHReflect.MaskFourier91
