import EHReflect.MaskSlab91
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Finset Limit Filter Topology MeasureTheory Moments
open Resolution.K91Hybrid
open Resolution.Thin57 (toll)
abbrev ell : ℝ := (Resolution.K91.dLarge:ℝ)
def qH (l : Parts) := (Q (fun x=>coarse (x/b)-baseG (20/b) x) l)^4
theorem residual_actual {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ} (he : EHAt (2^91))
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ι),GoodBase (S i)) (s : Bool)
    {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u : Filter ι),((board (S i)).front s).eval
      (fun w=>slabGate d t tau w*(residualTest coarse b 20 w)^4) ≤
      toll*(85/10)*Mask91.clippedRef tau qH+eps := by
  exact Mask91.residual_limit (ell:=ell) (d:=d) (tau:=tau) (t:=t) (b:=b) (lam:=20) (F:=coarse) (s:=s) he (eh_at_frozen (δ:=f) he le_rfl)
    (by norm_num [tau,Resolution.K91.tau])
    (by norm_num [tau,Resolution.K91.tau])
    (by norm_num [f,Resolution.K91.f])
    (by norm_num [f,tau,Resolution.K91.f,Resolution.K91.tau])
    (by norm_num [ell,Resolution.K91.dLarge,Resolution.K91.d,Resolution.K91.t])
    (by norm_num [ell,Resolution.K91.dLarge,Resolution.K91.d,Resolution.K91.t])
    (by norm_num [d,Resolution.K91.d])
    (by norm_num [d,Resolution.K91.d])
    (by norm_num [t,Resolution.K91.t])
    (by norm_num [ell,d,Resolution.K91.dLarge,Resolution.K91.d,Resolution.K91.t])
    (by norm_num [ell,d,t,Resolution.K91.dLarge,Resolution.K91.d,Resolution.K91.t])
    Hybrid91.profile_info.smooth.continuous hS hX heps
#print axioms residual_actual
end EHReflect.Arithmetic.Frozen91
