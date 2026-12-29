import EHReflect.K91RankPartnerActual
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Set Moments Filter Topology
open DirectMark224 Resolution.Aux224
open Resolution.Sharp (aux_guard224)
theorem rankPartner_event91 {ι : Type*} {u : Filter ι} {S : ι→ℕ} {o : Mode}
    {δ eps w s B E : ℝ} {r : ℕ} {G : ℝ→ℝ}
    (he : EHAt (stride224 δ)) (ho : o.Allowed) (hd : 0<δ)
    (hS : Tendsto S u atTop) (hgood : ∀ᶠ i in u,GoodBase (S i))
    (hr : 2≤r) (hw : 0<w) (hw' : w≤1) (hhead : (r:ℝ)*w≤9/10)
    (hG : SmoothCost 7 B G) (hends : Ends G) (hGs : ∀ x,s<x→G x=0)
    (hE : energy497 G≤E)
    (hroom : ((r:ℝ)-1)/r+2*w+2*s≤1-o.loss-δ) (heps : 0<eps) :
    ∀ᶠ i in u,(o.row (board (S i))).eval (fun z=>rankPartnerGate91 r (1/2^15) G (o.a z) (o.c z))≤
      (101/100)/w*E*(21/2)^(r-1)/((r-1).factorial:ℝ)+eps := by
  let rho : ℝ := 1/2^15
  let T : ℝ := ((r:ℝ)-1)/r
  let J := partnerTest91 rho T w G
  let M : ℝ := 1/rho^(r-1)*B^2
  let c : ℝ := (101/100)/w*(21/2)^(r-1)
  have hc : 0<c := by dsimp [c];positivity
  have hfact : 0<((r-1).factorial:ℝ) := by positivity
  let eta : ℝ := eps*((r-1).factorial:ℝ)/(2*c)
  have heta : 0<eta := by dsimp [eta];positivity
  have hshort : ∀ᶠ i in u,J.ShortTest o (S i) (r-1) {1} δ M :=
    (hS.eventually window_eventual).mono fun _ hi=>partnerShort91 (by norm_num [rho]) (by norm_num [rho]) hw hG hGs hroom hi.log_pos
  have hval : ∀ᶠ i in u,J.value (S i) (r-1) {1}≤c*(E+eta) := by
    filter_upwards [hS.eventually window_eventual,hS.eventually (rough15_mass91 he),hS.eventually aux_guard224,
      hS.eventually (sized_eventual hw hw'),hS.eventually (norm_fixed hG hends hE heta)] with i hi hm hA hwS hN
    obtain ⟨hA0,hA1⟩ := hA _ hwS
    rw [show J=partnerTest91 rho T w G from rfl,partnerTest91,Test.plain_value]
    have hEq : probe (S i) (r-1) (fun x=>partnerPay91 rho T x*(Test.norm (S i) (auxLane w)*Test.norm (S i) (Lane.squared G)))=
      (Test.norm (S i) (auxLane w)*Test.norm (S i) (Lane.squared G))*probe (S i) (r-1) (partnerPay91 rho T) := by
      unfold probe;rw [mul_sum];apply sum_congr rfl;intro _ _;ring
    rw [hEq]
    have hP := (partnerProbe91 (k:=r-1) (rho:=rho) (T:=T) (by norm_num [rho]) (by norm_num [rho]) hi.log_pos).trans
      (pow_le_pow_left₀ (sum_nonneg fun _ _=>by positivity) hm _)
    have hEn : 0≤E+eta := hN.1.trans hN.2
    have hh := mul_le_mul (mul_le_mul hA1 hN.2 hN.1 (by positivity)) hP
      (probe_nn (partnerPay_nn91 (T:=T) (by norm_num [rho]) (by norm_num [rho])) _ _) (by positivity)
    exact hh.trans_eq (by dsimp [c];ring)
  have H := Test.observe_upper224_at_level (J:=fun _=>J) (K:=fun _=>{1}) (ε:=eps*((r-1).factorial:ℝ)/2)
    he ho hd hS hgood hshort hval tendsto_const_nhds (by positivity)
  filter_upwards [H,hS.eventually (log_gap_zero.eventually (gt_mem_nhds (show (0:ℝ)<1/10 by norm_num)))] with i hi hg
  have hP := (rankPartner_charge91 ho G hr (rho:=rho) (by norm_num [rho]) (by norm_num [rho]) hw hhead hg.le).trans hi
  have hEq : c*eta=eps*((r-1).factorial:ℝ)/2 := by dsimp [eta];field_simp [hc.ne'];ring
  have hR : ((101/100)/w*E*(21/2)^(r-1)/((r-1).factorial:ℝ)+eps)*((r-1).factorial:ℝ)=
    c*(E+eta)+eps*((r-1).factorial:ℝ)/2 := by
    rw [mul_add c,hEq]
    dsimp [c]
    field_simp [hfact.ne',hw.ne']
    ring
  apply (mul_le_mul_right hfact).mp
  rw [hR]
  simpa only [mul_comm (((r-1).factorial:ℝ))] using hP
#print axioms rankPartner_event91
end EHReflect.Arithmetic
