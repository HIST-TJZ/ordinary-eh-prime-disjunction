import EHReflect.K91BothBatchTest
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Filter Topology
namespace Batch
variable {ι : Type*} {u : Filter ι} {S : ι→ℕ} {o : Mode}

theorem marked_pair_event91 {J K : ℕ→Batch} {M N W V E F δ eps : ℝ}
    (he : EHAt (stride224 δ)) (ho : o.Allowed) (hd : 0<δ)
    (hS : Tendsto S u atTop) (hgood : ∀ᶠ i in u,GoodBase (S i))
    (hJ : ∀ᶠ X in atTop,(J X).Ready X M W E)
    (hK : ∀ᶠ X in atTop,(K X).Ready X N V F)
    (hm : ∀ X,(J X).K⊆primes X)
    (hroom : W+V≤1-o.loss-δ) (heps : 0<eps) :
    ∀ᶠ i in u,o.count (board (S i)) (fun Y Z=>(J (S i)).read (Real.log (S i)) Y*
      (K (S i)).read (Real.log (S i)) Z)≤E*F+eps := by
  have hErr := (((Slow.constant (M*N)).mul Slow.log).times (Test.totalRapid224_at_level he 1)).to_zero.comp hS
  have hmain := ((ho.ratio_limit_at_level he).comp hS).mul_const (E*F)
  rw [one_mul] at hmain
  have htotal := hmain.add hErr
  rw [add_zero] at htotal
  filter_upwards [hS.eventually hJ,hS.eventually hK,hgood,hS.eventually (ho.stage224 hd),
    htotal.eventually (gt_mem_nhds (lt_add_of_pos_right _ heps))] with i hi hj hg hs ht
  exact (both_marked91 (hs hg) hi hj (hm _) hroom).trans ht.le

theorem single_pair_event91 {L : Lane} {J : ℕ→Batch} {c A a E N V F δ eps : ℝ}
    (he : EHAt (stride224 δ)) (ho : o.Allowed) (hd : 0<δ)
    (hS : Tendsto S u atTop) (hgood : ∀ᶠ i in u,GoodBase (S i))
    (hc : 0≤c) (hL : L.Controls A a)
    (hNorm : ∀ᶠ X in atTop,0≤Test.norm X L ∧ c*Test.norm X L≤E)
    (hJ : ∀ᶠ X in atTop,(J X).Ready X N V F)
    (hroom : a+V≤1-o.loss-δ) (heps : 0<eps) :
    ∀ᶠ i in u,o.count (board (S i)) (fun Y Z=>c*L.actual (Real.log (S i)) Y*
      (J (S i)).read (Real.log (S i)) Z)≤E*F+eps := by
  have hErr := ((Test.totalRapid224_at_level he 0).to_zero.comp hS).const_mul (c*A*N)
  rw [mul_zero] at hErr
  have hmain := ((ho.ratio_limit_at_level he).comp hS).mul_const (E*F)
  rw [one_mul] at hmain
  have htotal := hmain.add hErr
  rw [add_zero] at htotal
  filter_upwards [hS.eventually hNorm,hS.eventually hJ,hgood,hS.eventually (ho.stage224 hd),
    htotal.eventually (gt_mem_nhds (lt_add_of_pos_right _ heps))] with i hi hj hg hs ht
  exact (both_single91 (hs hg) hj hc hL hi.1 hi.2 hroom).trans ht.le
#print axioms marked_pair_event91
#print axioms single_pair_event91
end Batch
end EHReflect.Arithmetic
