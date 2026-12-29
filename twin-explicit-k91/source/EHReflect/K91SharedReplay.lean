import EHReflect.K91ThirdSharedBase
import EHReflect.K91LocalSharedBase
import EHReflect.K91PureAggregate
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Finset Limit Moments MeasureTheory Filter Topology
open EHReflect.K91Mixed EHReflect.Moments.Coupled
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 300000

variable {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
variable (he : EHAt (2^91)) (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ι),GoodBase (S i))
include he hS hX

theorem fine_mixed_third91 (s : Bool) {a : Parts→ℝ}
    (hready : Ready u S (.direct s) fine f (27/2) (3*f) (26*f) a)
    (R : ℕ) (hR : 50*f*((R:ℝ)+396)≤1) :
    (∀ k i : ℕ, i≤k → k<R → ∀ᵐ t ∂simplex k 1,
      |defect i (error (error (signed (M u S fine f) a))) t|≤(Resolution.K91.delta:ℝ)) ∧
    (∀ k i : ℕ, 1 ≤ i → i≤k → k<R → ∀ᵐ t ∂simplex k 1,
      |defect i (Moments.side (error (signed (M u S fine f) a))) t|≤(Resolution.K91.delta:ℝ)) := by
  let C := hready.2.1
  let F := signed (M u S fine f) a
  let δ := 42100*f^2
  have hf : 0<f := by norm_num [f,Resolution.K91.f]
  have hδ : 0≤δ := by unfold δ; positivity
  have hF := signed_all C.basic (M u S fine f)
  have hSym := signed_sym C.symm (M u S fine f)
  have hsize : (27/2)/f≤δ*T91^3 := by norm_num [δ,T91,f,Resolution.K91.f]
  have hglob := fine_pure_third_global91 he hS hX s hready
  have hglob' : Almost (fun t=>|error (error (error F)) t|≤23*δ) := by
    intro k
    filter_upwards [hglob k] with t ht
    exact ht.trans (by unfold δ; nlinarith [sq_nonneg f])
  have hloc : ∀ k<R+393, ∀ᵐ t ∂simplex k 1, |error (error (error F)) t|≤δ := by
    intro k hk
    apply fine_pure_third_local91 he hS hX s hready k
    unfold Four.rankFactor
    have hh : ((k:ℝ)+3)+1≤(R:ℝ)+396 := by exact_mod_cast (show k+3+1≤R+396 by omega)
    refine (mul_le_mul_of_nonneg_left ?_ (show 0≤50*f by positivity)).trans hR
    push_cast
    linarith
  have ha := density_mixed_local91 ((hF 0).meas) hSym
    (show 0≤(27/2)/f by positivity) hδ C.signed_size hsize hglob' R hloc
  have he : (Resolution.K91.delta:ℝ)=513*92*δ := by
    unfold Resolution.K91.delta δ f
    push_cast
    ring
  rw [he]
  exact ha

theorem fine_regular_raw91 (s : Bool) {a : Parts→ℝ}
    (hready : Ready u S (.direct s) fine f (27/2) (3*f) (26*f) a) (h0 : a [1]=0) :
    |∫ t, (t.getD 0 0*t.getD 1 0*t.getD 2 0)^2*a t ∂simplex 2 1|≤
      (1547/(3*5040):ℝ)*(Resolution.K91.delta:ℝ) := by
  have hR : 50*f*((7:ℝ)+396)≤1 := by norm_num [f,Resolution.K91.f]
  have h := fine_mixed_third91 he hS hX s hready 7 hR
  exact density_grade9_raw222 hready.2.1.basic hready.2.1.symm (M u S fine f)
    (by norm_num [Resolution.K91.delta,Resolution.K91.f])
    (fun k i hi hk=>h.1 k i hi (by omega))
    (fun k i hi hk hr=>h.2 k i hi hk (by omega)) h0

theorem fine_slab_moment91 (s : Bool) {a : Parts→ℝ}
    (hready : Ready u S (.direct s) fine f (27/2) (3*f) (26*f) a) (h0 : a [1]=0)
    (n : ℕ) (hn : 2≤n) (hR : 50*f*((n:ℝ)+401)≤1) :
    |integralMom a [2,2,n]|≤2*((n:ℝ)+7)^3*(Resolution.K91.delta:ℝ)*
      (phi91 2 (5/3) (1/3+4*Real.log ((n:ℝ)+7))+
       phi91 1 (29/20+depthMean n) (1/3+4*Real.log ((n:ℝ)+7))) := by
  have h := fine_mixed_third91 he hS hX s hready (n+5) (by push_cast;convert hR using 1 <;> ring)
  exact density_general_22n91 hready.2.1.basic hready.2.1.symm (M u S fine f)
    (by norm_num [Resolution.K91.delta,Resolution.K91.f]) n hn
    (fun k i hi hk=>h.1 k i hi (by omega))
    (fun k i hi hk hr=>h.2 k i hi hk (by omega)) h0

#print axioms fine_mixed_third91
#print axioms fine_regular_raw91
#print axioms fine_slab_moment91
end EHReflect.Arithmetic.Frozen91
