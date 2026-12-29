import EHReflect.K91BothBatch
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Filter Topology
namespace Batch

theorem both_marked91 {J K : Batch} {X : ℕ} {M N W V E F δ : ℝ} {o : Mode}
    (hr : Stage224 o X δ) (hJ : J.Ready X M W E) (hK : K.Ready X N V F)
    (hm : J.K⊆primes X) (hroom : W+V≤1-o.loss-δ) :
    o.count (board X) (fun Y Z=>J.read (Real.log X) Y*K.read (Real.log X) Z) ≤
      o.ratio X*(E*F)+(M*N*logOne X)*Test.totalError224 δ 1 X := by
  let T := K.pairedTest false (J.pickPay91 X) (J.pickLane91 X)
  have hw := hr.toStage.base.window
  have hlocal : T.ShortTest o X 1 K.K δ (M*N*logOne X) := by
    apply Test.Local.short _ hw.log_pos hK.pts (mul_nonneg (mul_nonneg hJ.nn hK.nn) (logOne_pos X).le)
    intro x hx hx' p hp hpay
    have hj : ∃ q∈J.K,x=[coord X q] := by
      by_contra h
      exact hpay (by simp [T,pairedTest,pickPay91,h])
    obtain ⟨hq,he⟩ := pick_spec91 hj
    let q := J.pick91 X x
    obtain ⟨B,a,hB,hBpay,hBroom⟩ := hJ.local_ctrl q hq
    obtain ⟨C,c,hC,hCpay,hCroom⟩ := hK.local_ctrl p hp
    have hsize := DirectMark224.coord_sized hw (hm hq)
    have hinv : 1/coord X q≤logOne X := by
      apply (div_le_iff₀ hsize.pos).mpr
      have h := hsize.large
      unfold logOne
      nlinarith only [h,hsize.pos]
    have hprice : |J.pickPay91 X x*K.pay p| *B*C≤M*N*logOne X := by
      rw [pickPay91,if_pos hj,abs_mul,abs_div,abs_of_pos hsize.pos]
      calc
        _ = (|J.pay q| *B)*(|K.pay p| *C)*(1/coord X q) := by dsimp [q];ring
        _ ≤ (M*N)*logOne X := mul_le_mul
          (mul_le_mul hBpay hCpay (mul_nonneg (abs_nonneg _) hC.nn) hJ.nn) hinv
          (div_nonneg (by norm_num) hsize.pos.le) (mul_nonneg hJ.nn hK.nn)
    refine ⟨B,C,a,c,hB,hC,?_,?_⟩
    · simpa only [T,pairedTest,Bool.false_eq_true,if_false,mul_assoc] using hprice
    · rw [he,List.sum_singleton]
      linarith only [hBroom,hCroom,hroom]
  have h := sub_le_iff_le_add'.mp (abs_le.mp (hlocal.estimate224 hr)).2
  have hobs : T.observed o X 1 K.K =
      o.count (board X) (fun Y Z=>J.read (Real.log X) Y*K.read (Real.log X) Z) := by
    rw [show T=K.pairedTest false (J.pickPay91 X) (J.pickLane91 X) from rfl,paired_observed]
    change o.charge X 1 (fun x T Z=>J.pickPay91 X x*((J.pickLane91 X x).actual (Real.log X) T*K.read (Real.log X) Z))=_
    rw [show (o.charge X 1 fun x T Z => J.pickPay91 X x*((J.pickLane91 X x).actual (Real.log X) T*K.read (Real.log X) Z))=
      o.charge X 1 (fun x T Z=>(J.pickPay91 X x*(J.pickLane91 X x).actual (Real.log X) T)*K.read (Real.log X) Z) from by
        congr 1;funext x T Z;ring,Mode.charge_right]
    apply le_antisymm <;> apply hr.toStage.allowed.count_mono <;> intro Y Z hY hZ <;>
      rw [pick_read91 hY hm]
  have hvalue : T.value X 1 K.K=K.amount X*J.amount X := by
    rw [show T=K.pairedTest false (J.pickPay91 X) (J.pickLane91 X) from rfl,paired_value,pick_probe91 hw.log_pos hm]
  rw [hobs,hvalue] at h
  apply h.trans
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_left (by
    rw [mul_comm (K.amount X)]
    exact mul_le_mul hJ.upper hK.upper hK.lower hJ.amount_nn) (hr.toStage.allowed.ratio_nn _)

theorem both_single91 {F₀ : Lane} {J : Batch} {X : ℕ} {A a E N V H δ c : ℝ} {o : Mode}
    (hr : Stage224 o X δ) (hJ : J.Ready X N V H) (hc : 0≤c) (hf : F₀.Controls A a)
    (hE0 : 0≤Test.norm X F₀) (hE : c*Test.norm X F₀≤E)
    (hroom : a+V≤1-o.loss-δ) :
    o.count (board X) (fun Y Z=>c*F₀.actual (Real.log X) Y*J.read (Real.log X) Z) ≤
      o.ratio X*(E*H)+(c*A*N)*Test.totalError224 δ 0 X := by
  let T := J.pairedTest false (fun _=>c) (fun _=>F₀)
  have hw := hr.toStage.base.window
  have hl : T.ShortTest o X 0 J.K δ (c*A*N) := by
    apply Test.Local.short _ hw.log_pos hJ.pts (mul_nonneg (mul_nonneg hc hf.nn) hJ.nn)
    intro x hx _ p hp _
    have hx' := List.length_eq_zero_iff.mp hx
    subst x
    obtain ⟨B,b,hB,hpay,hroom'⟩ := hJ.local_ctrl p hp
    refine ⟨A,B,a,b,hf,hB,?_,?_⟩
    · change |c*J.pay p| * (A*B)≤_
      rw [abs_mul,abs_of_nonneg hc]
      calc
        _ = (c*A)*(|J.pay p| *B) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpay (mul_nonneg hc hf.nn)
    · simp only [List.sum_nil,zero_add]
      linarith only [hroom,hroom']
  have h := sub_le_iff_le_add'.mp (abs_le.mp (hl.estimate224 hr)).2
  rw [show T=J.pairedTest false (fun _=>c) (fun _=>F₀) from rfl,paired_observed,paired_value,
    Mode.charge_empty] at h
  change o.count (board X) (fun Y Z=>c*(F₀.actual (Real.log X) Y*J.read (Real.log X) Z))≤_ at h
  have hp : probe X 0 (fun _=>c*Test.norm X F₀)=c*Test.norm X F₀ := by simp [probe,words,probeWt,digits]
  rw [hp] at h
  have hnn : 0≤c*Test.norm X F₀ := mul_nonneg hc hE0
  have hh := mul_le_mul hE hJ.upper hJ.lower (hnn.trans hE)
  have he := mul_le_mul_of_nonneg_left hh (hr.toStage.allowed.ratio_nn X)
  rw [mul_comm (J.amount X)] at h
  simpa only [mul_assoc] using h.trans (add_le_add_right he _)
#print axioms both_marked91
#print axioms both_single91
end Batch
end EHReflect.Arithmetic
