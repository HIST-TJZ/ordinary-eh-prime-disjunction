import EHReflect.DirectMarkReady224
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Limit Filter Topology Finset
open DirectMark224 Resolution.Aux224
open Resolution.Sharp (aux_guard224)
set_option maxHeartbeats 400000

theorem roughPair_two_event91 {ι : Type*} {u : Filter ι} {S : ι→ℕ} {o : Mode}
    {δ A R eps : ℝ} (he : EHAt (stride224 δ)) (ho : o.Allowed) (hδ : 0<δ)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in u,GoodBase (S i))
    (ha : 0<A) (ha' : A≤1) (hr : 0<R) (hr' : R≤1) (hroom : 2*A+2*R≤1-o.loss-δ)
    (heps : 0<eps) :
    ∀ᶠ i in u,o.count (board (S i)) (fun Y Z=>(auxLane A).actual (Real.log (S i)) Y*
      (auxLane R).actual (Real.log (S i)) Z)≤((101/100)/A)*((101/100)/R)+eps := by
  let J := Test.purePair (auxLane A) (auxLane R)
  let C : ℝ := ((101/100)/A)*((101/100)/R)
  have hshort : ∀ᶠ i in u,J.ShortTest o (S i) 0 {1} δ 1 :=
    (hS.eventually window_eventual).mono fun i hw=>by
      simpa only [J,one_mul] using
        (Test.pair_short (o:=o) (X:=S i) (δ:=δ) (aux_ctrl ha) (aux_ctrl hr) hroom hw.log_pos)
  have hval : ∀ᶠ i in u,J.value (S i) 0 {1}≤C := by
    filter_upwards [hS.eventually aux_guard224,hS.eventually (sized_eventual ha ha'),
      hS.eventually (sized_eventual hr hr')] with i hG hA hR
    obtain ⟨h0,h1⟩ := hG _ hA
    obtain ⟨h2,h3⟩ := hG _ hR
    change (Test.purePair (auxLane A) (auxLane R)).value (S i) 0 {1}≤C
    rw [Test.pair_value]
    exact mul_le_mul h1 h3 h2 (by positivity)
  have H := Test.observe_upper224_at_level (J:=fun _=>J) (K:=fun _=>{1}) (ε:=eps)
    he ho hδ hS hX hshort hval tendsto_const_nhds heps
  filter_upwards [H] with i hi
  change (Test.purePair (auxLane A) (auxLane R)).observed o (S i) 0 {1}≤C+eps at hi
  rw [Test.pair_observed] at hi
  exact hi
#print axioms roughPair_two_event91
end EHReflect.Arithmetic.Frozen91
