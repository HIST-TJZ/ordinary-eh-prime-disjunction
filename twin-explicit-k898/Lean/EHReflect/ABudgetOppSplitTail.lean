import EHReflect.ABudgetOppFastBill
noncomputable section
namespace EHReflect.Resolution.ABudgetOppSplit
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open Path Short Moments Weighted Separate Leibniz Geo

theorem sum_high {M : ℕ} (hm : 2 ≤ M) (N t : ℕ) :
    (∑ n ∈ (range N).filter (fun n => t ≤ n),
      ((2:ℝ)^(n+1)/(n+1).factorial)*(∫ x, Geo.probe M x ∂simplex n 1)) ≤
      Four.dy t * (162*(M:ℝ)^5) := by
  let a := ∫ x, geom M x ∂unitMeasure
  have hp : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have ha : 0≤a := geomNonneg M
  have h₂ : Real.exp a ≤ 3*(M:ℝ) := by
    apply (Real.exp_le_exp.mpr (logCost hm)).trans
    rw [Real.exp_add,Real.exp_log hp]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_d9]) hp.le
  have h₄ : Real.exp (4*a) ≤ (3*(M:ℝ))^4 := by
    calc
      _ = (Real.exp a)^4 := by rw [show 4*a=(a+a)+(a+a) by ring]; simp only [Real.exp_add]; ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h₂ 4
  have hterm (n : ℕ) (hn : t≤n) :
      ((2:ℝ)^(n+1)/(n+1).factorial)*(∫ x, Geo.probe M x ∂simplex n 1) ≤
        Four.dy t * (2*(M:ℝ))*((4*a)^n/n.factorial) := by
    have h₀ : ((2:ℝ)^(n+1)/(n+1).factorial)*(∫ x, Geo.probe M x ∂simplex n 1) ≤
        (2*(M:ℝ))*((2*a)^n/n.factorial) := by
      refine (mul_le_mul_of_nonneg_left (probeSimplex M n) (by positivity)).trans ?_
      have h₁ : (n.factorial:ℝ) ≤ (n+1).factorial := by exact_mod_cast Nat.factorial_le (Nat.le_succ n)
      have h₅ := div_le_div_of_nonneg_left (show 0 ≤ (2*a)^n by positivity) (by positivity) h₁
      convert (mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 2*(M:ℝ) by positivity)) using 1
      rw [pow_succ,mul_pow]
      unfold a
      ring
    refine h₀.trans ?_
    have h₃ : (2:ℝ)^t ≤ (2:ℝ)^n := pow_le_pow_right₀ (by norm_num) hn
    have hdy : Four.dy t * (2:ℝ)^n ≥ 1 := by
      rw [Four.dy,div_pow,one_pow,div_mul_eq_mul_div,one_mul]
      exact (le_div_iff₀ (by positivity : 0<(2:ℝ)^t)).mpr (by simpa only [one_mul] using h₃)
    have h₅ := mul_le_mul_of_nonneg_right hdy (show 0≤(2*a)^n/n.factorial by positivity)
    rw [one_mul] at h₅
    calc
      _ ≤ (2*(M:ℝ))*(Four.dy t * (2:ℝ)^n * ((2*a)^n/n.factorial)) :=
        mul_le_mul_of_nonneg_left h₅ (by positivity)
      _ = _ := by have hh : (2:ℝ)^n*(2*a)^n=(4*a)^n := by rw [← mul_pow]; congr 1; ring
                  calc
                    _ = Four.dy t*(2*(M:ℝ))*(((2:ℝ)^n*(2*a)^n)/n.factorial) := by ring
                    _ = _ := by rw [hh]
  refine (sum_le_sum (fun n hn => hterm n (mem_filter.mp hn).2)).trans ?_
  rw [← mul_sum]
  have hs := (sum_le_sum_of_subset_of_nonneg (filter_subset (fun n : ℕ => t ≤ n) (range N)) (fun n _ _ =>
    show 0≤(4*a)^n/n.factorial by positivity)).trans
      (Real.sum_le_exp_of_nonneg (show 0≤4*a by positivity) N)
  calc
    _ ≤ (Four.dy t * (2*(M:ℝ)))* (3*(M:ℝ))^4 := mul_le_mul_of_nonneg_left (hs.trans h₄) (mul_nonneg (Four.dy_pos t).le (by positivity))
    _ = _ := by ring
#print axioms sum_high
end EHReflect.Resolution.ABudgetOppSplit
