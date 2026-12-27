import EHReflect.K497DynamicFourth
import EHReflect.K497Eligible
import EHReflect.K497ThinRanks
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 3000
namespace EHReflect.Resolution.K497Integration
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open Thin Opposite
variable {v : Ultrafilter ℕ} {S : ℕ→ℕ}

theorem scope_supported {n : ℕ} (hn : n∈range (maxRank τ)) : f≤scope n := by
  have hN : maxRank τ = 2^270 := by
    unfold maxRank
    rw [show (2/τ:ℝ)=((2^270:ℕ):ℝ) by norm_num [τ]]
    simp
  have h : (n:ℝ)+1≤2^270 := by
    have h := Nat.succ_le_of_lt (mem_range.mp hn)
    rw [hN] at h
    exact_mod_cast h
  unfold scope
  have hden : 0<50*((n:ℝ)+1) := by positivity
  refine le_trans ?_ (one_div_le_one_div_of_le (by positivity : 0<50*((n:ℝ)+1)) (show 50*((n:ℝ)+1)≤50*2^270 by linarith))
  rw [fine_eq]
  norm_num

theorem fourthRankAt (he : EHAt (level fineIndex)) (hS : Tendsto S v atTop)
    (hX : ∀ᶠ i in (v : Filter ℕ),GoodBase (S i)) (s : Bool) :
    ∀ n∈range (maxRank τ), UpperRanks v (fun i=>scopedRow (τ/400) ((board (S i)).front s))
      last first (scope n) 0 reserve := by
  intro n hn
  exact K497Thin.thin_rank (supported n_ge he (scope_supported hn)) s Sharp.guardEventually hS hX
    ((eligible_eventual he).and eligible_large) (by norm_num [τ]) (scope_pos n) (scope_le n)
    (by norm_num [K497Thin.toll,reserve])

theorem fourthActual (he : EHAt (level fineIndex)) (hS : Tendsto S v atTop)
    (hX : ∀ᶠ i in (v : Filter ℕ),GoodBase (S i)) (s : Bool)
    (hweight : (∑ n∈range (maxRank τ),50*((n:ℝ)+1)*natInt n (τ/2) 1 (testFour (sieveProfile b)))≤2^68/b) :
    ∀ᶠ i in (v:Filter ℕ),((board (S i)).front s).eval (earned b τ (τ/400))≤2^95/b+2 :=
  fourthAt (fourthRankAt he hS hX s) (Board.front_other (E:=fun i=>board (S i)) hS s)
    (Board.front_basic (E:=fun i=>board (S i)) hS s).pos hweight

#print axioms scope_supported
#print axioms fourthRankAt
#print axioms fourthActual
end EHReflect.Resolution.K497Integration
