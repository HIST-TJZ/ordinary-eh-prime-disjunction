import EHReflect.ABudgetOppSplitOdds
import EHReflect.OppBill

/-! A geometric polynomial majorizes the unweighted rank test. Its doubled logarithmic mass costs two extra powers of the degree. -/
noncomputable section
namespace EHReflect.Resolution.ABudgetOppSplit
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open scoped ContDiff

open Path Short Moments Weighted Separate Leibniz Geo
open ABudgetFlip (Data)
open Alternate (oddRanks item bill) 

theorem sum_doubled {M : ℕ} (hm : 2 ≤ M) (N : ℕ) :
    (∑ n ∈ range N, ((2:ℝ)^(n+1)/(n+1).factorial)*(∫ t, Geo.probe M t ∂simplex n 1)) ≤ 18*(M:ℝ)^3 := by
  let a := ∫ x, geom M x ∂unitMeasure
  have hp : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have ha : 0≤a := geomNonneg M
  have h₂ : Real.exp a ≤ 3*(M:ℝ) := by
    apply (Real.exp_le_exp.mpr (logCost hm)).trans
    rw [Real.exp_add,Real.exp_log hp]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_d9]) hp.le
  have h₃ : Real.exp (2*a) ≤ (3*(M:ℝ))^2 := by
    rw [two_mul,Real.exp_add,← sq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h₂ 2
  have hterm (n : ℕ) : ((2:ℝ)^(n+1)/(n+1).factorial)*(∫ t, Geo.probe M t ∂simplex n 1) ≤
      (2*(M:ℝ))*((2*a)^n/n.factorial) := by
    refine (mul_le_mul_of_nonneg_left (probeSimplex M n) (by positivity)).trans ?_
    have h₄ : (n.factorial:ℝ) ≤ (n+1).factorial := by exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    have h₅ := div_le_div_of_nonneg_left (show 0 ≤ (2*a)^n by positivity) (by positivity) h₄
    convert (mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 2*(M:ℝ) by positivity)) using 1
    rw [pow_succ,mul_pow]
    unfold a
    ring
  refine (sum_le_sum (fun n _ => hterm n)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (show 0≤2*a by positivity) N)
    (by positivity)).trans ((mul_le_mul_of_nonneg_left h₃ (by positivity : 0≤2*(M:ℝ))).trans_eq (by ring))

variable {m L a G q : ℕ} {v : Ultrafilter ℕ} {S : ℕ → ℕ} {c : Parts → ℝ}

theorem Budget.amount (b : Budget m L a G q) (h : Data v S m c) :
    bill L a c ≤ 1/4 := by
  let M := Speed.length L a
  let H := fun n : ℕ => ((2:ℝ)^(n+1)/(n+1).factorial)*(∫ t, Geo.probe M t ∂simplex n 1)
  have hH (n : ℕ) : 0≤H n := by
    apply mul_nonneg (by positivity)
    apply integral_nonneg_of_ae
    filter_upwards [simplex_ae n 1] with t ht
    exact probeNN M t ht.2.1
  have he : ∑ n ∈ oddRanks a, item L a n c ≤ Four.dy q*(18*(M:ℝ)^3) := by
    calc
      _ ≤ ∑ n ∈ oddRanks a, Four.dy q*H n := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hn,ho⟩ := mem_filter.mp hn
        have ht := b.probe h (mem_range.mp hn) ho
        unfold item
        refine (mul_le_mul_of_nonneg_left ht (by positivity : 0≤((2:ℝ)^(n+1)/(n+1).factorial))).trans_eq ?_
        unfold H M
        ring
      _ = Four.dy q*(∑ n ∈ oddRanks a,H n) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => hH n)).trans
        (sum_doubled (orderLarge _) _)) (Four.dy_pos q).le
  apply (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 64)).trans
  have hu := (up2 64 6 (by norm_num) (by norm_num)).mul
    ((upDy q).mul ((up2 18 5 (by norm_num) (by norm_num)).mul ((orderBound (L+a+2)).pow 3)))
  exact hu.le (show Down 2 (1/4) (-2) by constructor <;> norm_num)
    (by have := b.total; norm_num only [Nat.cast_ofNat];omega)


#print axioms sum_doubled
#print axioms Budget.amount

end EHReflect.Resolution.ABudgetOppSplit
