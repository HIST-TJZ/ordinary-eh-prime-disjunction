import EHReflect.DirectMarkBoard224
noncomputable section
namespace EHReflect.Arithmetic.DirectMark224
open Short Finset Limit
open Resolution.Aux224

def sqrtMass (X : ℕ) (w : ℝ) := ∑ p ∈ upto X w,(1/(p:ℝ))*Real.sqrt (coord X p)

theorem sqrtMass_nn {X : ℕ} {w : ℝ} : 0≤sqrtMass X w := by
  unfold sqrtMass; positivity

theorem aux_ctrl {w : ℝ} (hw : 0<w) : (auxLane w).Controls 1 (2*w) := by
  rw [← one_pow 2]
  apply Lane.square_ctrl
  · intro x _
    rw [rescale,abs_of_nonneg (aux_bounds _).1]
    exact (aux_bounds _).2
  · intro x hx
    exact aux_zero_right ((one_le_div hw).mpr hx.le)

theorem singleton_ready {X : ℕ} {a c B E : ℝ} {H : ℝ→ℝ}
    (hc : 0≤c) (hH : (Lane.squared H).Controls B a)
    (hn : 0≤Test.norm X (Lane.squared H)) (hE : Test.norm X (Lane.squared H)≤E) :
    (singletonBatch c H).Ready X (c*B) a (c*E) := by
  refine ⟨singleton_subset_iff.mpr (mem_insert_self _ _),mul_nonneg hc hH.nn,?_,?_,?_⟩
  · intro p hp
    obtain rfl := mem_singleton.mp hp
    refine ⟨B,a,hH,?_,?_⟩
    · simp [singletonBatch,abs_of_nonneg hc]
    · simp [coord]
  · simp [singletonBatch,Batch.amount]
    positivity
  · simpa [singletonBatch,Batch.amount] using mul_le_mul_of_nonneg_left hE hc

theorem markedQ_ready {X : ℕ} {w lam B a E : ℝ} {H : ℝ→ℝ}
    (hw : 0<w) (hlam : 0<lam) (hl : 0<Real.log X) (hB : 0≤B)
    (hctrl : ∀ z>0,(Lane.squared (quotientStep H z)).Controls B a)
    (hnorm : ∀ p ∈ upto X w,0≤Test.norm X (Lane.squared (quotientStep H (coord X p))) ∧
      Test.norm X (Lane.squared (quotientStep H (coord X p)))≤E) :
    (markedQ X w lam H).Ready X (Real.sqrt w/(2*lam)*B) (w+a) (E/(2*lam)*sqrtMass X w) := by
  have hpay (p : ℕ) (hp : p∈upto X w) :
      (markedQ X w lam H).pay p=Real.sqrt (coord X p)/(2*lam) := by
    have hz := (coord_range hl (upto_mem.mp hp).1).1
    have hs := Real.sq_sqrt hz.le
    have ht := Real.sqrt_pos.2 hz
    unfold markedQ
    field_simp [hlam.ne',ht.ne']
    rw [← hs,Real.sqrt_sq ht.le]; ring
  refine ⟨(filter_subset _ _).trans (subset_insert _ _),by positivity,?_,?_,?_⟩
  · intro p hp
    have hz := (coord_range hl (upto_mem.mp hp).1).1
    refine ⟨B,a,hctrl _ hz,?_,add_le_add_right (upto_mem.mp hp).2 _⟩
    rw [hpay p hp,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (upto_mem.mp hp).2) (by positivity)) hB
  · apply sum_nonneg
    intro p hp
    rw [hpay p hp]
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hnorm p hp).1
  · unfold Batch.amount sqrtMass
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    rw [hpay p hp]
    calc
      _ ≤ (1/(p:ℝ))*(Real.sqrt (coord X p)/(2*lam))*E :=
        mul_le_mul_of_nonneg_left (hnorm p hp).2 (by positivity)
      _ = _ := by ring

theorem markedR_ready {X : ℕ} {w lam C : ℝ} (hw : 0<w) (hlam : 0<lam)
    (hl : 0<Real.log X)
    (hnorm : ∀ p ∈ upto X w,0≤Test.norm X (auxLane (coord X p)) ∧
      Test.norm X (auxLane (coord X p))≤C/(coord X p)) :
    (markedR X w lam).Ready X (w*lam*Real.sqrt w/2) (3*w) (C*lam/2*sqrtMass X w) := by
  refine ⟨(filter_subset _ _).trans (subset_insert _ _),by positivity,?_,?_,?_⟩
  · intro p hp
    have hz := (coord_range hl (upto_mem.mp hp).1).1
    have he := upto_mem.mp hp |>.2
    refine ⟨1,2*coord X p,aux_ctrl hz,?_,by linarith only [he]⟩
    change |coord X p*(lam*Real.sqrt (coord X p))/2| *1≤_
    rw [abs_of_nonneg (by positivity),mul_one]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    calc
      _ ≤ w*(lam*Real.sqrt w) := mul_le_mul he (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) hlam.le) (by positivity) hw.le
      _ = _ := by ring
  · apply sum_nonneg
    intro p hp
    have hz := (coord_range hl (upto_mem.mp hp).1).1
    exact mul_nonneg (mul_nonneg (by positivity) (by change 0≤coord X p*(lam*Real.sqrt (coord X p))/2; positivity)) (hnorm p hp).1
  · unfold Batch.amount sqrtMass
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hz := (coord_range hl (upto_mem.mp hp).1).1
    change (1/(p:ℝ))*(coord X p*(lam*Real.sqrt (coord X p))/2)*Test.norm X (auxLane (coord X p))≤_
    calc
      _ ≤ (1/(p:ℝ))*(coord X p*(lam*Real.sqrt (coord X p))/2)*(C/coord X p) :=
        mul_le_mul_of_nonneg_left (hnorm p hp).2 (by positivity)
      _ = _ := by rw [show (1/(p:ℝ))*(coord X p*(lam*Real.sqrt (coord X p))/2)*(C/coord X p)=(coord X p*(C/coord X p))*((1/(p:ℝ))*lam*Real.sqrt (coord X p)/2) by ring,mul_comm (coord X p) (C/coord X p),div_mul_cancel₀ _ hz.ne']; ring

#print axioms markedQ_ready
#print axioms markedR_ready
end EHReflect.Arithmetic.DirectMark224
