import EHReflect.OppBill

/-! Evaluate all finitely many odd-rank probes on the same sequence of prime-weighted rows. -/
noncomputable section
namespace EHReflect.Resolution.Alternate
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open scoped ContDiff

open Path Short Moments Weighted Separate Leibniz Geo 

def test (m L a n : ℕ) : Pair → ℝ :=
  ((2:ℝ)^(n+1) / (n+1).factorial) •
    marked last first (Path.width (2^m)) n (Geo.probe (Speed.length L a))

def tests (m L a : ℕ) (y : Pair) : ℝ := ∑ n ∈ oddRanks a, test m L a n y

theorem test_nn (m L a n : ℕ) (y : Pair) : 0 ≤ test m L a n y :=
  mul_nonneg (by positivity) (marked_nn reverseFacing _ _ (probeNN _) _)

theorem tests_nn (m L a : ℕ) (y : Pair) : 0 ≤ tests m L a y :=
  sum_nonneg fun n _ => test_nn _ _ _ n y

variable {m L a G q : ℕ} {v : Ultrafilter ℕ} {S : ℕ → ℕ} {c : Parts → ℝ}

theorem Budget.layer (b : Budget m L a G q) {n : ℕ} (hn : n < 2^a) :
    50*Path.width (2^m)*Four.rankFactor n ≤ 1 := by
  have hr : Four.rankFactor n ≤ (2:ℝ)^a := by
    rw [Four.rankFactor]
    exact_mod_cast (show n+1 ≤ 2^a from hn)
  have hm := Path.width_pos (pairGe b.main)
  have ht := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 50*Path.width (2^m))
  apply ht.trans
  exact (((up2 50 6 (by norm_num) (by norm_num)).mul (Weighted.wide m)).mul
    (up2Pow a)).leOne (by have := b.limit; omega)

theorem Budget.limit_sum (b : Budget m L a G q) (h : Data v S m c)
    (hs : Tendsto S v atTop) :
    Tendsto (fun i => 64*((board (S i)).front false).eval (tests m L a))
      v (𝓝 (bill L a c)) := by
  have hz := Board.front_other (E:=fun i => board (S i)) hs false
  have hh : Tendsto (fun i => ∑ n ∈ oddRanks a,
      ((board (S i)).front false).eval (test m L a n))
      v (𝓝 (∑ n ∈ oddRanks a, item L a n c)) := by
    apply tendsto_finset_sum
    intro n hn
    have ht := h.family.exact hz (Path.width_pos (pairGe b.main))
      (b.layer (mem_range.mp (mem_filter.mp hn).1)) _ (probeCont (Speed.length L a))
    simpa only [test,Row.smul,item] using ht.const_mul ((2:ℝ)^(n+1) / (n+1).factorial)
  have he (i : ℕ) : ((board (S i)).front false).eval (tests m L a) =
      ∑ n ∈ oddRanks a, ((board (S i)).front false).eval (test m L a n) := by
    unfold Row.eval tests
    simp only [mul_sum]
    rw [sum_comm]
  simp_rw [he]
  exact hh.const_mul 64

#print axioms test_nn
#print axioms tests_nn
#print axioms Budget.layer
#print axioms Budget.limit_sum

end EHReflect.Resolution.Alternate
