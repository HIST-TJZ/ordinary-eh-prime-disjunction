import EHReflect.K497OuterAt
import EHReflect.ThinSplit
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 3000
namespace EHReflect.Resolution.K497Integration
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open Thin Opposite
variable {β : Type*} {v : Ultrafilter ℕ} {R : ℕ→Row β Pair}

def scope (n : ℕ) : ℝ := 1/(50*((n:ℝ)+1))
def reserve : ℝ := 2^27

theorem scope_pos (n : ℕ) : 0<scope n := by unfold scope;positivity
theorem scope_le (n : ℕ) : scope n≤1 := by unfold scope;apply (div_le_one (by positivity)).2;nlinarith [show (0:ℝ)≤n from Nat.cast_nonneg n]
theorem scope_rank (n : ℕ) : 50*(scope n+0)*Four.rankFactor n≤1 := by
  unfold scope Four.rankFactor
  rw [add_zero]
  have h : 0<(n:ℝ)+1 := by positivity
  field_simp [h.ne']

theorem variable_cover (w : Pair) (hs : |(last w).sum-1|≤1/2) :
    Speed.upper b τ (τ/400) w≤∑ n∈range (maxRank τ),
      Speed.piece τ (scope n) last first (testFour (sieveProfile b)) n (projectLast w) := by
  have hp := fun n (_ : n∈range (maxRank τ))=> Speed.piece_nn (b:=scope n) τ_pos reverseFacing
    (testFour_nn (sieveProfile b)) n (projectLast w)
  by_cases hx : w ∈ {w | τ≤least (last w) ∧ τ/400≤least (first w)}
  · rw [Speed.upper,Speed.gain,indicator_of_mem hx]
    have hl : (last w).length≤maxRank τ :=
      rank_bound τ_pos (by norm_num [τ]) (by linarith only [(abs_le.mp hs).2]) hx.1
    have hn : (last w).length≠0 := by
      intro hz
      rw [List.length_eq_zero_iff.mp hz,List.sum_nil] at hs
      norm_num at hs
    obtain ⟨n,e⟩:=Nat.exists_eq_succ_of_ne_zero hn
    apply le_trans _ (single_le_sum hp (mem_range.mpr (show n<maxRank τ by omega)))
    have h₂ : 2*(τ/2)≤least (last w) := by linarith only [hx.1]
    rw [Speed.piece,marked,show last (projectLast w)=last w from rfl,if_pos e,
      square_rough (scope_pos n) (scope_le n) (show scope n≤least (first (projectLast w)) from scope_le n),
      mul_one,recover (half_pos τ_pos) (by norm_num [τ]) h₂ e]
  · rw [Speed.upper,Speed.gain,indicator_of_not_mem hx]
    exact sum_nonneg hp

theorem variable_row {r : Row β Pair} (hp : r.Pos) (hs : Holds r (fun w=>|(last w).sum-1|≤1/2)) :
    r.eval (earned b τ (τ/400))≤∑ n∈range (maxRank τ),(scopedRow (τ/400) r).eval
      (Speed.piece τ (scope n) last first (testFour (sieveProfile b)) n) := by
  simp_rw [scoped_eval]
  unfold Row.eval
  rw [sum_comm (s:=range (maxRank τ))]
  apply sum_le_sum
  intro i hi
  by_cases hw : r.w i=0
  · simp [hw]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left ?_ (hp i hi))
  unfold earned
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (variable_cover _ (hs i hi hw)) (indicator3_nn _ _)

theorem fourthAt (h : ∀ n∈range (maxRank τ),
    UpperRanks v (fun i=>scopedRow (τ/400) (R i)) last first (scope n) 0 reserve)
    (hs : unitRows v R last) (hp : ∀ᶠ i in (v : Filter ℕ),(R i).Pos)
    (hweight : (∑ n∈range (maxRank τ), 50*((n:ℝ)+1)*natInt n (τ/2) 1 (testFour (sieveProfile b)))≤2^68/b) :
    ∀ᶠ i in (v : Filter ℕ),(R i).eval (earned b τ (τ/400))≤2^95/b+2 := by
  let N := maxRank τ
  let ε := 1/((N:ℝ)+1)
  have hε : 0<ε := by unfold ε;positivity
  have he : (N:ℝ)*ε≤1 := by
    unfold ε
    rw [mul_one_div]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hc : Continuous (testFour (sieveProfile b)) :=
    (Q_cont (Limit.profile_smooth b).continuous).pow 4
  have ht : ∀ᶠ i in (v : Filter ℕ),∀ n∈range N,
      (scopedRow (τ/400) (R i)).eval (Speed.piece τ (scope n) last first (testFour (sieveProfile b)) n)≤
      reserve/scope n*natInt n (τ/2) 1 (testFour (sieveProfile b))+ε :=
    (eventually_all_finset _).mpr fun n hn =>
      Speed.testOne (h n hn) (scoped_unit hs _) (by norm_num [reserve])
        (scope_pos n) (by simpa using scope_pos n) τ_pos (by norm_num [τ])
        (scope_rank n) hc (testFour_nn _) ε hε
  filter_upwards [hp,hs (1/2) (by norm_num),ht] with i hpos hunit htest
  apply (variable_row hpos hunit).trans ((sum_le_sum htest).trans ?_)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  have hEq : ∑ n∈range N,reserve/scope n*natInt n (τ/2) 1 (testFour (sieveProfile b))=
    reserve*(∑ n∈range N,50*((n:ℝ)+1)*natInt n (τ/2) 1 (testFour (sieveProfile b))) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    unfold scope
    rw [div_div_eq_mul_div,div_one]
    ring
  rw [hEq]
  exact (add_le_add (mul_le_mul_of_nonneg_left hweight (by norm_num [reserve])) he).trans
    (by norm_num [reserve,b])
#print axioms variable_cover
#print axioms variable_row
#print axioms fourthAt
end EHReflect.Resolution.K497Integration
