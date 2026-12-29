import EHReflect.MaskMixedTotals91
import EHReflect.MaskNatural91
noncomputable section
namespace EHReflect.MaskFourier91
open EHReflect.Arithmetic EHReflect.Arithmetic.Hybrid91
open EHReflect.Arithmetic.Mask91
open EHReflect.Arithmetic.Frozen91
open MeasureTheory Filter Set Finset
set_option maxHeartbeats 400000

theorem reference_cap91 {tau b : ℝ} (ht : 0<tau) (ht' : tau≤1) (hub : tau/2≤b) (hb' : b<1) :
    clippedRef tau (fun l=>(Q (Hresidual b) l)^4)≤(5/10^13)/b+32/10^11 := by
  have hu : 0<tau/2 := by positivity
  have hb:=hu.trans_le hub
  let q : Parts→ℝ := fun l=>(Q (Hresidual b) l)^4
  have hq : Continuous q := by
    have hp : Continuous (fun x:ℝ=>profile (x/b)) := profile_smooth.continuous.comp (continuous_id.div_const b)
    have hg : Continuous (Resolution.K91Hybrid.baseG (20/b)) := by unfold Resolution.K91Hybrid.baseG Resolution.K91Hybrid.ExpP;fun_prop
    unfold q Hresidual
    exact (Q_cont (hp.sub hg)).pow 4
  have hqN : ∀ l,0≤q l := fun l=>by unfold q;positivity
  refine (natural_bound ht ht' hq hqN).trans ?_
  let N := ⌈1/tau⌉₊
  have hR : naturalRef tau q≤
      8*(∑ n∈range N,natInt n (tau/2) 1 (mixedH (tau/2) b))+
      648*(∑ n∈range N,natInt n (tau/2) 1 (mixedE (tau/2) b)) := by
    unfold naturalRef
    change (∑ n∈range N,natInt n (tau/2) 1 (reciprocalPay tau q))≤_
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro n hn
    have h0 := (STest.const (n+1) 8).mul (mixedH_test hu b (n+1))
    have h1 := (STest.const (n+1) 648).mul (mixedE_test hu hb (n+1))
    have h := natInt_mono hu le_rfl (EHReflect.Limit.continuous_STest (reciprocal_cont ht hq) (n+1)) (h0.add h1)
      (fun l _ hl _=>H4_split_full hu hub hl)
    rw [natInt_add hu le_rfl h0 h1,natInt_const_mul,natInt_const_mul] at h
    exact h
  exact H4_cap_assembly hb hR (Hsmall_total hu hub hb' N) (Esmall_total hu hub hb' N)

theorem frozen_reference_cap :
    Mask91.clippedRef Frozen91.tau Frozen91.qH≤(5/10^13)/Frozen91.b+32/10^11 := by
  exact reference_cap91 (tau:=Frozen91.tau) (b:=Frozen91.b)
    (by norm_num [Frozen91.tau,Resolution.K91.tau])
    (by norm_num [Frozen91.tau,Resolution.K91.tau])
    (by norm_num [Frozen91.tau,Frozen91.b,Resolution.K91.tau,Resolution.K91.b])
    (by norm_num [Frozen91.b,Resolution.K91.b])

#print axioms frozen_reference_cap
end EHReflect.MaskFourier91
