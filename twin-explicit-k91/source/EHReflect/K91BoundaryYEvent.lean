import EHReflect.K91BoundaryEvent
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Set Finset Filter Topology
open DirectMark224 Resolution.Aux224
set_option maxHeartbeats 2000000

theorem boundaryY_event91 {ι : Type*} {u : Filter ι} {S : ι→ℕ} {o : Mode}
    {δ eps w rho R l1 B E1 E2 : ℝ} {G : ℝ→ℝ} {r : ℕ}
    (he : EHAt (stride224 δ)) (ho : o.Allowed) (hδ : 0<δ)
    (hS : Tendsto S u atTop) (hgood : ∀ᶠ i in u,GoodBase (S i))
    (hr : 2≤r) (hw : 0<w) (hw' : w≤1) (hhead : (r:ℝ)*w≤9/10)
    (hrho : 0<rho) (hRT : rho≤((r:ℝ)-1)/r) (hsmall : (r:ℝ)*rho<9/10)
    (hG : SmoothCost 7 B G) (hends : Ends G) (hGs : ∀ x,R<x→G x=0)
    (hE1 : energy497 G≤E1) (hE2 : cumulative (deriv (deriv G)) 1≤E2)
    (hR : 0<R) (hvR : rho≤R) (hl1 : 0<l1)
    (hroom : ((r:ℝ)-1)/r+(rho+2*R)+2*w≤1-o.loss-δ) (heps : 0<eps) :
    ∀ᶠ i in u,(o.row (board (S i))).eval (fun z=>rankBoundary91 r rho false G (o.a z) (o.c z))≤
      (((r:ℝ)-1)/r)^(r-1)/((r-1).factorial:ℝ)*
      ((101/100)/w*((E2/(2*l1)+(101/100)*l1/2)*(2*Real.sqrt rho)))+eps := by
  let T := ((r:ℝ)-1)/r
  let P := T^(r-1)
  let c := (101/100:ℝ)/w
  let k := r-2
  have hrp : 0<(r:ℝ) := by exact_mod_cast (by omega : 0<r)
  have hT : T≤1 := (div_le_one hrp).mpr (by linarith)
  have hrho' := hRT.trans hT
  have hfact : 0<((r-1).factorial:ℝ) := by positivity
  have hkk : k+1=r-1 := by dsimp [k];omega
  let f := fun eta=>c*P*(((E2+eta)/(2*l1)+(101/100)*l1/2)*(2*Real.sqrt rho+eta))
  have hf : Continuous f := by unfold f;fun_prop
  have h0 : f 0=c*P*((E2/(2*l1)+(101/100)*l1/2)*(2*Real.sqrt rho)) := by unfold f;ring
  let err := eps*((r-1).factorial:ℝ)
  have herr : 0<err := by unfold err;positivity
  obtain ⟨eta,heta,hsmallEta⟩ : ∃ eta : ℝ,0<eta ∧ f eta<f 0+err/2 := by
    have H := hf.continuousAt.eventually (gt_mem_nhds (show f 0<f 0+err/2 by linarith))
    obtain ⟨d,hd',hδ⟩ := Metric.mem_nhds_iff.mp H
    exact ⟨d/2,half_pos hd',hδ (show d/2∈Metric.ball 0 d by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hd')];linarith)⟩
  have hready := ready_eventual he hG hends hGs hE1 hE2 hR hrho hvR hrho' (l0:=1) one_pos hl1 heta
  have hQ := boundaryBatch_event91 (J:=fun X=>markedQ X rho l1 G) (k:=k) (eps:=err/4) false
    he ho hδ hS hgood hw hw' hrho hRT hT (hready.mono fun X h=>h.2.2.1) hroom (by positivity)
  have hR := boundaryBatch_event91 (J:=fun X=>markedR X rho l1) (k:=k) (eps:=err/4) false
    he ho hδ hS hgood hw hw' hrho hRT hT (hready.mono fun X h=>h.2.2.2) hroom (by positivity)
  rw [hkk] at hQ hR
  filter_upwards [hQ,hR,hS.eventually (log_gap_zero.eventually (gt_mem_nhds (show (0:ℝ)<1/10 by norm_num)))] with i hi hj hgap
  have hB := boundary_small_major91 (o:=o) (X:=S i) ho G hr hrho hrho' hw hhead hsmall hgap.le hl1
  have H := hB.trans (add_le_add hi hj)
  have hEq : c*((E2+eta)/(2*l1)*(2*Real.sqrt rho+eta))*P+err/4+
    (c*((101/100)*l1/2*(2*Real.sqrt rho+eta))*P+err/4)=f eta+err/2 := by unfold f;ring
  change ((r-1).factorial:ℝ)*(o.row (board (S i))).eval (fun z=>rankBoundary91 r rho false G (o.a z) (o.c z))≤
    c*((E2+eta)/(2*l1)*(2*Real.sqrt rho+eta))*P+err/4+
    (c*((101/100)*l1/2*(2*Real.sqrt rho+eta))*P+err/4) at H
  rw [hEq] at H
  have hh : ((r-1).factorial:ℝ)*(o.row (board (S i))).eval (fun z=>rankBoundary91 r rho false G (o.a z) (o.c z))≤
      c*P*((E2/(2*l1)+(101/100)*l1/2)*(2*Real.sqrt rho))+err := by linarith only [H,hsmallEta,h0]
  apply (mul_le_mul_left hfact).mp
  convert hh using 1
  unfold err c P T
  field_simp [hfact.ne',hw.ne']
  ring
#print axioms boundaryY_event91
end EHReflect.Arithmetic
