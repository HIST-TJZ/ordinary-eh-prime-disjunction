import EHReflect.K91RankBoundaryTransfer
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Filter Topology
open DirectMark224 Resolution.Aux224 Lower91
open Resolution.Sharp (aux_guard224)

theorem boundaryBatch_event91 {ι : Type*} {u : Filter ι} {S : ι→ℕ} {o : Mode}
    {δ eps w rho T M W E : ℝ} {k : ℕ} {J : ℕ→Batch} (s : Bool)
    (he : EHAt (stride224 δ)) (ho : o.Allowed) (hδ : 0<δ)
    (hS : Tendsto S u atTop) (hgood : ∀ᶠ i in u,GoodBase (S i))
    (hw : 0<w) (hw' : w≤1) (hrho : 0<rho) (hRT : rho≤T) (hT : T≤1)
    (hJ : ∀ᶠ X in atTop,(J X).Ready X M W E)
    (hroom : T+W+2*w≤1-o.loss-δ) (heps : 0<eps) :
    ∀ᶠ i in u,Batch.incomeGeneric aux (J (S i)) false (boundaryPay91 T rho s) w o (S i) (k+1)≤
      (101/100)/w*E*(if s then ((k+1:ℕ):ℝ)*rho*T^k else T^(k+1))+eps := by
  let c : ℝ := (101/100)/w
  let P : ℝ := if s then ((k+1:ℕ):ℝ)*rho*T^k else T^(k+1)
  let eta : ℝ := eps/(2*(c*|E|+1))
  have hc : 0<c := by dsimp [c];positivity
  have heta : 0<eta := by dsimp [eta];positivity
  have hE : 0≤E := by obtain ⟨_,ht⟩ := hJ.exists; exact ht.amount_nn
  have hP : 0≤P := by
    have hTn := hrho.le.trans hRT
    unfold P
    split <;> positivity
  have hprobe := boundaryProbe_limit91 he hrho hRT hT k s eta heta
  have hErr := ((Test.totalRapid224_at_level he (k+1)).to_zero.comp hS).const_mul M
  rw [mul_zero] at hErr
  have hmain := ((ho.ratio_limit_at_level he).comp hS).mul_const (E*(c*(P+eta)))
  rw [one_mul] at hmain
  have htot := hmain.add hErr
  rw [add_zero] at htot
  filter_upwards [hS.eventually hJ,hS.eventually aux_guard224,hS.eventually (sized_eventual hw hw'),
    hS.eventually hprobe,hS.eventually (ho.stage224 hδ),hgood,
    htot.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos heps)))] with i hj hg hws hp hs hx hpay
  obtain ⟨h0,h1⟩ := hg w hws
  have H := hj.income_leGeneric (hs hx) aux_info h0 h1 hw (boundaryPay_bound91 T rho s (k+1))
    (boundaryPay_room91 s (k+1) hroom) false
  rw [one_mul] at H
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hc.le) hE)
    (ho.ratio_nn (S i))
  dsimp only [Function.comp_def] at hpay
  have heta' : c*E*eta≤eps/2 := by
    have hCE : c*E≤c*|E|+1 := by
      rw [abs_of_nonneg hE]
      linarith
    have H := mul_le_mul_of_nonneg_right hCE heta.le
    have heq : (c*|E|+1)*eta=eps/2 := by dsimp [eta];field_simp;ring
    rwa [heq] at H
  nlinarith only [H,hmul,hpay.le,heta']

#print axioms boundaryBatch_event91
end EHReflect.Arithmetic
