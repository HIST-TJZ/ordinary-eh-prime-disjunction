import EHReflect.ABudgetOppSplitHigh
import EHReflect.ABudgetOppSplitEvents
import EHReflect.OppEvents

/-! Evaluate all finitely many odd-rank probes on the same sequence of prime-weighted rows. -/
noncomputable section
namespace EHReflect.Resolution.ABudgetOppSplit
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open scoped ContDiff

open Path Short Moments Weighted Separate Leibniz Geo
open ABudgetFlip (Data)
open Alternate (oddRanks item bill test tests test_nn tests_nn) 

variable {m L a G q : ℕ} {v : Ultrafilter ℕ} {S : ℕ → ℕ} {c : Parts → ℝ}

theorem high_layer (hmain : 1≤m) (hlimit : a+6≤64*m) {n : ℕ} (hn : n < 2^a) :
    50*Path.width (2^m)*Four.rankFactor n ≤ 1 := by
  have hr : Four.rankFactor n ≤ (2:ℝ)^a := by
    rw [Four.rankFactor]
    exact_mod_cast (show n+1 ≤ 2^a from hn)
  have hm := Path.width_pos (pairGe hmain)
  have ht := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 50*Path.width (2^m))
  apply ht.trans
  exact (((up2 50 6 (by norm_num) (by norm_num)).mul (Weighted.wide m)).mul
    (up2Pow a)).leOne (by have := hlimit; omega)


theorem high_limit_sum {s : ℕ} (hm : 1≤m) (hlimit : a+6≤64*m) (h : Data v S m c)
    (hs : Tendsto S v atTop) :
    Tendsto (fun i => 64*((board (S i)).front false).eval (highTests m L a s))
      v (𝓝 (highBill L a s c)) := by
  have hz := Board.front_other (E:=fun i => board (S i)) hs false
  have hh : Tendsto (fun i => ∑ n ∈ highRanks a s,
      ((board (S i)).front false).eval (test m L a n))
      v (𝓝 (∑ n ∈ highRanks a s, item L a n c)) := by
    apply tendsto_finset_sum
    intro n hn
    have ht := h.family.exact hz (Path.width_pos (pairGe hm))
      (high_layer hm hlimit (mem_range.mp (mem_filter.mp (mem_filter.mp hn).1).1)) _ (probeCont (Speed.length L a))
    simpa only [test,Row.smul,item] using ht.const_mul ((2:ℝ)^(n+1) / (n+1).factorial)
  have he (i : ℕ) : ((board (S i)).front false).eval (highTests m L a s) =
      ∑ n ∈ highRanks a s, ((board (S i)).front false).eval (test m L a n) := by
    unfold Row.eval highTests
    simp only [mul_sum]
    rw [sum_comm]
  simp_rw [he]
  exact hh.const_mul 64

#print axioms high_limit_sum

end EHReflect.Resolution.ABudgetOppSplit
