import EHReflect.K91BoundaryBatchEvent
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Set Finset Filter Topology
open DirectMark224 Resolution.Aux224
set_option maxHeartbeats 2000000

theorem boundaryX_event91 {ι : Type*} {u : Filter ι} {S : ι→ℕ} {o : Mode}
    {δ eps w rho v R l0 l1 B E1 E2 : ℝ} {G : ℝ→ℝ} {r : ℕ}
    (he : EHAt (stride224 δ)) (ho : o.Allowed) (hδ : 0<δ)
    (hS : Tendsto S u atTop) (hgood : ∀ᶠ i in u,GoodBase (S i))
    (hr : 2≤r) (hw : 0<w) (hw' : w≤1) (hhead : (r:ℝ)*w≤9/10)
    (hrho : 0<rho) (hRT : rho≤((r:ℝ)-1)/r) (hsmall : (r:ℝ)*rho<9/10)
    (hG : SmoothCost 7 B G) (hends : Ends G) (hGs : ∀ x,R<x→G x=0)
    (hE1 : energy497 G≤E1) (hE2 : cumulative (deriv (deriv G)) 1≤E2)
    (hR : 0<R) (hv : 0<v) (hvR : v≤R) (hv' : v≤1) (hl0 : 0<l0) (hl1 : 0<l1)
    (hroom : ((r:ℝ)-1)/r+(v+2*R)+2*w≤1-o.loss-δ) (heps : 0<eps) :
    ∀ᶠ i in u,(o.row (board (S i))).eval (fun z=>rankBoundary91 r rho true G (o.a z) (o.c z))≤
      ((r-1:ℕ):ℝ)*rho*(((r:ℝ)-1)/r)^(r-2)/((r-1).factorial:ℝ)*
      ((101/100)/w*rate v l0 l1 E1 E2)+eps := by
  let T := ((r:ℝ)-1)/r
  let P := ((r-1:ℕ):ℝ)*rho*T^(r-2)
  let c := (101/100:ℝ)/w
  let k := r-2
  have hrp : 0<(r:ℝ) := by exact_mod_cast (by omega : 0<r)
  have hT : T≤1 := (div_le_one hrp).mpr (by linarith)
  have hrho' := hRT.trans hT
  have hfact : 0<((r-1).factorial:ℝ) := by positivity
  have hkk : k+1=r-1 := by dsimp [k];omega
  let f := fun eta=>c*P*((E1+eta)/(2*l0)+l0/2*((101/100)/v)+
      ((E2+eta)/(2*l1)+(101/100)*l1/2)*(2*Real.sqrt v+eta))
  have hf : Continuous f := by unfold f;fun_prop
  have h0 : f 0=c*P*rate v l0 l1 E1 E2 := by unfold f rate;ring
  let err := eps*((r-1).factorial:ℝ)
  have herr : 0<err := by unfold err;positivity
  obtain ⟨eta,heta,hsmallEta⟩ : ∃ eta : ℝ,0<eta ∧ f eta<f 0+err/2 := by
    have H := hf.continuousAt.eventually (gt_mem_nhds (show f 0<f 0+err/2 by linarith))
    obtain ⟨d,hd',hδ⟩ := Metric.mem_nhds_iff.mp H
    exact ⟨d/2,half_pos hd',hδ (show d/2∈Metric.ball 0 d by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hd')];linarith)⟩
  have hcase : ∀ᶠ i in u,∀ j∈(Finset.univ : Finset (Fin 4)),Batch.incomeGeneric aux (absBatch91 (S i) v l0 l1 G j) false
      (boundaryPay91 T rho true) w o (S i) (r-1)≤c*absE91 E1 E2 v l0 l1 eta j*P+err/8 :=
    (eventually_all_finset _).mpr fun j _=>by
      have H := boundaryBatch_event91 (J:=fun X=>absBatch91 X v l0 l1 G j) (k:=k) (eps:=err/8)
        true he ho hδ hS hgood hw hw' hrho hRT hT
        (absBatch_ready91 he hG hends hGs hE1 hE2 hR hv hvR hv' hl0 hl1 heta j) hroom (by positivity)
      rw [hkk] at H
      simpa only [if_true,show ((k+1:ℕ):ℝ)=((r-1:ℕ):ℝ) by exact_mod_cast hkk] using H
  filter_upwards [hcase,hS.eventually (log_gap_zero.eventually (gt_mem_nhds (show (0:ℝ)<1/10 by norm_num)))] with i hi hgap
  have hB := boundary_major91 (o:=o) (X:=S i) ho G hr hrho hrho' hw hhead hsmall hgap.le hv hl0 hl1
  have H := hB.trans (sum_le_sum (fun j hj=>hi j hj))
  have hEq : (∑ j:Fin 4,(c*absE91 E1 E2 v l0 l1 eta j*P+err/8))=f eta+err/2 := by
    calc
      _ = ∑ j:Fin 4,((c*P)*absE91 E1 E2 v l0 l1 eta j+err/8) := by
        apply sum_congr rfl
        intro j hj
        ring
      _ = _ := by
        rw [sum_add_distrib,←mul_sum,absE_sum91]
        norm_num [f] <;> ring
  rw [hEq] at H
  have hh : ((r-1).factorial:ℝ)*(o.row (board (S i))).eval (fun z=>rankBoundary91 r rho true G (o.a z) (o.c z))≤
      c*P*rate v l0 l1 E1 E2+err := by linarith only [H,hsmallEta,h0]
  apply (mul_le_mul_left hfact).mp
  convert hh using 1
  unfold err c P T
  field_simp [hfact.ne',hw.ne']
  ring

#print axioms boundaryX_event91
end EHReflect.Arithmetic
