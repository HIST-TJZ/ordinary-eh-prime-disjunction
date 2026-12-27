import EHReflect.RadiusMesh

/-! Use the rank cutoff to choose a local switch scale. Every projection will come from the original prime boards. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate

def guard (i : ℕ) := min (Four.dy i) (1/1024) / 400

variable {L i r n : ℕ} {τ : ℝ}

theorem guard_pos (i : ℕ) : 0 < guard i := by
  have := Four.dy_pos i
  unfold guard
  positivity

theorem guard_le (i : ℕ) : guard i ≤ 1/1024/400 :=
  div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)

theorem guard_dy (i : ℕ) : guard i ≤ Four.dy i := by
  have := min_le_left (Four.dy i) (1/1024)
  unfold guard
  linarith only [this,Four.dy_pos i]

theorem guard_lower (hL : 10 ≤ L) (hi : i ≤ L) :
    Four.dy L/400 ≤ guard i := by
  have hh := (upDy L).le (downDy i) (by omega)
  have hu := (upDy L).le (downDy 10) (by omega)
  exact div_le_div_of_nonneg_right (le_min hh (hu.trans_eq (by norm_num [Four.dy])))
    (by norm_num)

theorem guard_width (ht : τ ≤ guard i) (ht' : 0 < τ) (hr : r ≤ 1024) (hn : n < r) :
    50*(guard i+τ)*Four.rankFactor n ≤ 1 := by
  have hg := guard_le i
  have hw : Four.rankFactor n ≤ 1024 := by
    rw [Four.rankFactor]
    exact_mod_cast (by omega : n+1 ≤ 1024)
  exact (mul_le_mul_of_nonneg_left hw
    (by have := guard_pos i;positivity : 0 ≤ 50*(guard i+τ))).trans (by linarith)

theorem dy_series (r : ℕ) : (∑ i ∈ range r, Four.dy i) = 2-2*Four.dy r := by
  induction r with
  | zero => norm_num [Four.dy]
  | succ r ih => rw [sum_range_succ,ih,Four.dy_succ,Four.low];ring

def unitPrice (i : ℕ) := Sharp.allowance/guard i*64 + 1

theorem guard_cost (i : ℕ) :
    2*Four.dy i * unitPrice i ≤ 870402 * (1+1024*Four.dy i) := by
  have hp := Four.dy_pos i
  have he : Four.dy i / min (Four.dy i) (1/1024) ≤ 1+1024*Four.dy i := by
    rcases le_total (Four.dy i) (1/1024) with h|h
    · rw [min_eq_left h,div_self hp.ne'];linarith
    · rw [min_eq_right h];linarith
  unfold unitPrice Sharp.allowance guard
  rw [div_div_eq_mul_div]
  refine le_trans (le_of_eq ?_) (show
    870400*(Four.dy i / min (Four.dy i) (1/1024))+2*Four.dy i ≤
      870402*(1+1024*Four.dy i) from by linarith only [he,hp])
  ring

theorem guard_total (hL : L ≤ 81) :
    (∑ i ∈ range (L+1), 2*Four.dy i * unitPrice i) ≤ (2:ℝ)^31 := by
  refine (sum_le_sum fun i _ => guard_cost i).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,← mul_sum,dy_series]
  have hl : (↑(L+1):ℝ) ≤ 82 := by exact_mod_cast (by omega : L+1 ≤ 82)
  linarith only [hl,Four.dy_pos (L+1)]

#print axioms guard_pos
#print axioms guard_le
#print axioms guard_dy
#print axioms guard_lower
#print axioms guard_width
#print axioms dy_series
#print axioms guard_cost
#print axioms guard_total

end EHReflect.Resolution.Radius
