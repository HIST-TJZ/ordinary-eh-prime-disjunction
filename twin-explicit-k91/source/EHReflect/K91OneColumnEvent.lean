import EHReflect.K91OneColumn
noncomputable section
namespace EHReflect.Arithmetic.DirectMark224
open Short Limit Finset Set Filter Topology Resolution.Aux224
open Resolution.Sharp (aux_guard224)
set_option maxHeartbeats 2000000

theorem primeAbs_event91 {ι : Type*} {u : Filter ι} {S : ι→ℕ} {o : Mode}
    {δ eps w v r l0 l1 B E1 E2 : ℝ} {G : ℝ→ℝ}
    (he : EHAt (stride224 δ)) (ho : o.Allowed) (hd : 0<δ)
    (hS : Tendsto S u atTop) (hgood : ∀ᶠ i in u,GoodBase (S i))
    (hw : 0<w) (hw' : w≤9/10) (hv : 0<v) (hvr : v≤r) (hv' : v≤1) (hr : 0<r)
    (hl0 : 0<l0) (hl1 : 0<l1)
    (hG : SmoothCost 7 B G) (hends : Ends G) (hGs : ∀ x,r<x→G x=0)
    (hE1 : energy497 G≤E1) (hE2 : cumulative (deriv (deriv G)) 1≤E2)
    (hroom : 2*w+(v+2*r)≤1-o.loss-δ) (heps : 0<eps) :
    ∀ᶠ i in u,(o.row (Arithmetic.board (S i))).eval (fun z=>primeAbs91 G (o.a z) (o.c z))≤
      (101/100)/w*rate v l0 l1 E1 E2+eps := by
  let c : ℝ := (101/100)/w
  let f := fun eta=>c*((E1+eta)/(2*l0)+l0/2*((101/100)/v)+
    ((E2+eta)/(2*l1)+(101/100)*l1/2)*(2*Real.sqrt v+eta))
  have hf : Continuous f := by unfold f;fun_prop
  have h0 : f 0=c*rate v l0 l1 E1 E2 := by unfold f rate;ring
  obtain ⟨eta,heta,hsmall⟩ : ∃ eta : ℝ,0<eta ∧ f eta<f 0+eps/2 := by
    have H := hf.continuousAt.eventually (gt_mem_nhds (show f 0<f 0+eps/2 by linarith))
    obtain ⟨d,hd',hδ⟩ := Metric.mem_nhds_iff.mp H
    exact ⟨d/2,half_pos hd',hδ (show d/2∈Metric.ball 0 d by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hd')];linarith)⟩
  have hNorm : ∀ᶠ X in atTop,0≤Test.norm X (auxLane w) ∧ 1*Test.norm X (auxLane w)≤c := by
    filter_upwards [aux_guard224,sized_eventual hw (hw'.trans (by norm_num))] with X hG hW
    simpa only [one_mul] using hG w hW
  have hcase : ∀ᶠ i in u,∀ j∈(Finset.univ : Finset (Fin 4)),
      o.count (Arithmetic.board (S i)) (fun Y Z=>(auxLane w).actual (Real.log (S i)) Y*
        (absBatch91 (S i) v l0 l1 G j).read (Real.log (S i)) Z)≤c*absE91 E1 E2 v l0 l1 eta j+eps/8 :=
    (eventually_all_finset _).mpr fun j _=>by
      have H := Batch.single_pair_event91 (L:=auxLane w) (c:=1) (E:=c) (eps:=eps/8)
        he ho hd hS hgood zero_le_one (aux_ctrl hw) hNorm
        (absBatch_ready91 he hG hends hGs hE1 hE2 hr hv hvr hv' hl0 hl1 heta j) hroom (by positivity)
      simpa only [one_mul] using H
  filter_upwards [hcase,hS.eventually (log_gap_zero.eventually (gt_mem_nhds (show (0:ℝ)<1/10 by norm_num)))] with i hi hgap
  rw [Mode.count_sym (o:=o) ho _ _ (fun _ _ _ _ h h'=>by simp [primeAbs91,h.length_eq,Q_perm h']),board_L]
  have hle := ho.count_mono (X:=S i) (fun Y Z hY hZ=>primeAbs_point91 hY hZ hw hw' hgap.le hv hl0 hl1 G)
  refine hle.trans ?_
  have hsum : o.count (Arithmetic.board (S i)) (fun Y Z=>(auxLane w).actual (Real.log (S i)) Y*major (S i) v l0 l1 G Z)=
      ∑ j:Fin 4,o.count (Arithmetic.board (S i)) (fun Y Z=>(auxLane w).actual (Real.log (S i)) Y*
        (absBatch91 (S i) v l0 l1 G j).read (Real.log (S i)) Z) := by
    simp_rw [absMajor_sum91]
    unfold Mode.count
    simp only [mul_sum]
    rw [sum_comm]
  rw [hsum]
  have H := sum_le_sum (fun j (_:j∈(Finset.univ : Finset (Fin 4)))=>hi j (mem_univ j))
  refine H.trans ?_
  rw [sum_add_distrib,←mul_sum,absE_sum91]
  norm_num
  change f eta+4*(eps/8)≤_
  rw [h0] at hsmall
  linarith only [hsmall]
#print axioms primeAbs_event91
end EHReflect.Arithmetic.DirectMark224
