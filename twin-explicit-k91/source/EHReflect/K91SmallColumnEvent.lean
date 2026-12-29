import EHReflect.K91OneColumnEvent
noncomputable section
namespace EHReflect.Arithmetic.DirectMark224
open Short Limit Finset Set Filter Topology Resolution.Aux224
open Resolution.Sharp (aux_guard224)
set_option maxHeartbeats 2000000

theorem primeSmallAbs_event91 {ι : Type*} {u : Filter ι} {S : ι→ℕ} {o : Mode}
    {δ eps w rho r l1 B E1 E2 : ℝ} {G : ℝ→ℝ}
    (he : EHAt (stride224 δ)) (ho : o.Allowed) (hd : 0<δ)
    (hS : Tendsto S u atTop) (hgood : ∀ᶠ i in u,GoodBase (S i))
    (hw : 0<w) (hw' : w≤9/10) (hv : 0<rho) (hvr : rho≤r) (hv' : rho≤1) (hr : 0<r)
    (hl1 : 0<l1)
    (hG : SmoothCost 7 B G) (hends : Ends G) (hGs : ∀ x,r<x→G x=0)
    (hE1 : energy497 G≤E1) (hE2 : cumulative (deriv (deriv G)) 1≤E2)
    (hroom : 2*w+(rho+2*r)≤1-o.loss-δ) (heps : 0<eps) :
    ∀ᶠ i in u,(o.row (Arithmetic.board (S i))).eval (fun z=>primeSmallAbs91 rho G (o.a z) (o.c z))≤
      (101/100)/w*((E2/(2*l1)+(101/100)*l1/2)*(2*Real.sqrt rho))+eps := by
  let c : ℝ := (101/100)/w
  let f := fun eta=>c*(((E2+eta)/(2*l1)+(101/100)*l1/2)*(2*Real.sqrt rho+eta))
  have hf : Continuous f := by unfold f;fun_prop
  have h0 : f 0=c*((E2/(2*l1)+(101/100)*l1/2)*(2*Real.sqrt rho)) := by unfold f;ring
  obtain ⟨eta,heta,hsmall⟩ : ∃ eta : ℝ,0<eta ∧ f eta<f 0+eps/2 := by
    have H := hf.continuousAt.eventually (gt_mem_nhds (show f 0<f 0+eps/2 by linarith))
    obtain ⟨d,hd',hδ⟩ := Metric.mem_nhds_iff.mp H
    exact ⟨d/2,half_pos hd',hδ (show d/2∈Metric.ball 0 d by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hd')];linarith)⟩
  have hNorm : ∀ᶠ X in atTop,0≤Test.norm X (auxLane w) ∧ 1*Test.norm X (auxLane w)≤c := by
    filter_upwards [aux_guard224,sized_eventual hw (hw'.trans (by norm_num))] with X hG hW
    simpa only [one_mul] using hG w hW
  have hready := ready_eventual he hG hends hGs hE1 hE2 hr hv hvr hv' (l0:=1) one_pos hl1 heta
  have hQ := Batch.single_pair_event91 (L:=auxLane w) (J:=fun X=>markedQ X rho l1 G) (c:=1) (E:=c) (eps:=eps/4)
    he ho hd hS hgood zero_le_one (aux_ctrl hw) hNorm (hready.mono fun X h=>h.2.2.1) hroom (by positivity)
  have hR := Batch.single_pair_event91 (L:=auxLane w) (J:=fun X=>markedR X rho l1) (c:=1) (E:=c) (eps:=eps/4)
    he ho hd hS hgood zero_le_one (aux_ctrl hw) hNorm (hready.mono fun X h=>h.2.2.2) hroom (by positivity)
  filter_upwards [hQ,hR,hS.eventually (log_gap_zero.eventually (gt_mem_nhds (show (0:ℝ)<1/10 by norm_num)))] with i hi hj hgap
  rw [Mode.count_sym (o:=o) ho _ _ (fun _ _ _ _ h h'=>by simp [primeSmallAbs91,h.length_eq,least_perm h',Q_perm h']),board_L]
  have hle := ho.count_mono (X:=S i) (fun Y Z hY hZ=>primeSmallAbs_point91 hY hZ hw hw' hgap.le hv' hl1 G)
  refine hle.trans ?_
  simp_rw [mul_add,Mode.count_add]
  have H := add_le_add hi hj
  simp only [one_mul] at H
  refine H.trans ?_
  change c*((E2+eta)/(2*l1)*(2*Real.sqrt rho+eta))+eps/4+
    (c*((101/100)*l1/2*(2*Real.sqrt rho+eta))+eps/4)≤_
  have hEq : c*((E2+eta)/(2*l1)*(2*Real.sqrt rho+eta))+eps/4+
    (c*((101/100)*l1/2*(2*Real.sqrt rho+eta))+eps/4)=f eta+eps/2 := by dsimp [f];ring
  rw [hEq,h0] at *
  linarith only [hsmall]
#print axioms primeSmallAbs_event91
end EHReflect.Arithmetic.DirectMark224
