import EHReflect.MaskMixedPoint91
noncomputable section
namespace EHReflect.MaskFourier91
open EHReflect.H4Color91 EHReflect.MaskRenewal91 EHReflect.Arithmetic.Hybrid91
open MeasureTheory Filter Set Finset
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 20000
theorem poly_small_sum {u b : ℝ} (hu : 0<u) (hb : 0<b) (N : ℕ)
    {q : Parts→ℝ} (hq : ∀ n,STest n q) (A B C : ℝ) :
    (∑ n∈range N,(∫ l,smallProd u b l*q l*(A+B*l.sum+C*l.sum^2) ∂cube n)/n.factorial)=
      A*smallSum N u b 0 q+B*smallSum N u b 2 q+C*smallSum N u b 3 q := by
  unfold smallSum
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun n hn=>?_
  let f0 : Parts→ℝ := fun l=>density u l*smallGate b l*tag 0 l*q l
  let f2 : Parts→ℝ := fun l=>density u l*smallGate b l*tag 2 l*q l
  let f3 : Parts→ℝ := fun l=>density u l*smallGate b l*tag 3 l*q l
  have hf (j : ℕ) : Integrable (fun l=>density u l*smallGate b l*tag j l*q l) (cube n) :=
    ((((density_test hu n).mul (smallGate_test b n)).mul (tag_test j n)).mul (hq n)).cube_integrable
  have h0 : Integrable f0 (cube n) := hf 0
  have h2 : Integrable f2 (cube n) := hf 2
  have h3 : Integrable f3 (cube n) := hf 3
  have he : (∫ l,smallProd u b l*q l*(A+B*l.sum+C*l.sum^2) ∂cube n)=
      ∫ l,A*f0 l+B*f2 l+C*f3 l ∂cube n := by
    apply integral_congr_ae
    filter_upwards [cube_box n] with l hl
    have hsum:= (sumBound hl.2).1
    rw [smallProd_gate hb]
    simp only [f0,f2,f3,tag,if_pos rfl,show ¬(2:ℕ)=0 by decide,show ¬(2:ℕ)=1 by decide,
      show ¬(3:ℕ)=0 by decide,show ¬(3:ℕ)=1 by decide,show ¬(3:ℕ)=2 by decide,if_false,if_true,max_eq_right hsum]
    ring
  rw [he]
  have he' : (∫ l,A*f0 l+B*f2 l+C*f3 l ∂cube n)=A*(∫ l,f0 l ∂cube n)+B*(∫ l,f2 l ∂cube n)+C*(∫ l,f3 l ∂cube n) := by
    calc
      _=(∫ l,A*f0 l+B*f2 l ∂cube n)+∫ l,C*f3 l ∂cube n := integral_add ((h0.const_mul _).add (h2.const_mul _)) (h3.const_mul _)
      _=(∫ l,A*f0 l ∂cube n)+(∫ l,B*f2 l ∂cube n)+∫ l,C*f3 l ∂cube n :=
        congrArg (fun z=>z+∫ l,C*f3 l ∂cube n) (integral_add (h0.const_mul A) (h2.const_mul B))
      _=_ := by rw [integral_const_mul,integral_const_mul,integral_const_mul]
  rw [he']
  unfold f0 f2 f3
  ring

theorem allSmall_Hrow {u b : ℝ} (hb : 0<b) (n : ℕ) :
    natInt n u 1 (restrictCount b (n+1) (mixedH u b))=natInt n u 1 (allSmallFun u b) := by
  apply natInt_congr
  intro l hlen _ _
  have hc : countSmall b l=(n+1:ℕ) ↔ ∀ x∈l,x≤b := by rw [←hlen];exact color_all_iff
  unfold restrictCount allSmallFun smallGate
  by_cases h : ∀ x∈l,x≤b
  · rw [if_pos (hc.mpr h),if_pos ((greatest_le hb.le).mpr h)]
    simp only [mixedH,smallList_all h,one_mul,smallH,maxInv]
    unfold Hscaled
    ring
  · rw [if_neg (fun hh=>h (hc.mp hh)),if_neg (fun hh=>h ((greatest_le hb.le).mp hh))]
    simp

theorem allSmall_Erow (u b : ℝ) (n : ℕ) : natInt n u 1 (restrictCount b (n+1) (mixedE u b))=0 := by
  refine (show natInt n u 1 (restrictCount b (n+1) (mixedE u b))=natInt n u 1 (fun _=>0) from ?_).trans (by simp [natInt])
  apply natInt_congr
  intro l hlen _ _
  have hc : countSmall b l=(n+1:ℕ) ↔ ∀ x∈l,x≤b := by rw [←hlen];exact color_all_iff
  unfold restrictCount
  by_cases h : ∀ x∈l,x≤b
  · rw [if_pos (hc.mpr h)]
    simp [mixedE,largeList_none h,Wbig]
  · rw [if_neg (fun hh=>h (hc.mp hh))]


#print axioms poly_small_sum
#print axioms allSmall_Hrow
end EHReflect.MaskFourier91
