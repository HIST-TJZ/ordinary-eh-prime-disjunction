import EHReflect.TinySlab91
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Finset Limit Filter Topology MeasureTheory Moments
open Resolution.K91Hybrid Tiny91

abbrev tau : ℝ := (Resolution.K91.tau:ℝ)
abbrev t : ℝ := (Resolution.K91.t:ℝ)
theorem tiny_actual {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ} (he : EHAt (2^91))
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ι),GoodBase (S i)) (s : Bool) :
    ∀ᶠ i in (u : Filter ι),((board (S i)).front s).eval ((tinySlab d t tau).indicator (coarsePayload coarse b))≤
      (70/15:ℝ)*5334*d*tau^2/b^3 := by
  have eh := eh_at_frozen (δ:=b/100) he (by norm_num [b,f,Resolution.K91.b,Resolution.K91.f])
  have hE : DirectMark224.cumulative (deriv (deriv coarse)) 1≤5334 :=
    Hybrid91.profile_energy2.trans (by norm_num)
  have h := slab_limit (F:=coarse) (b:=b) (d:=d) (t:=t) (tau:=tau) (δ:=b/100) (E:=5334) (ζ:=1)
    s eh (by norm_num [b,Resolution.K91.b]) (by norm_num [b,Resolution.K91.b])
    (by norm_num [b,Resolution.K91.b]) (by norm_num [d,Resolution.K91.d])
    (by norm_num [d,Resolution.K91.d]) (by norm_num [tau,Resolution.K91.tau]) (by norm_num [tau,Resolution.K91.tau])
    (by norm_num [b,tau,Resolution.K91.b,Resolution.K91.tau]) Hybrid91.profile_info hE one_pos hS hX
    (eps:=d) (by norm_num [d,Resolution.K91.d])
  exact h.mono fun i hi=>hi.trans (by norm_num [price,b,d,tau,Resolution.K91.b,Resolution.K91.d,Resolution.K91.tau])

#print axioms tiny_actual
end EHReflect.Arithmetic.Frozen91
