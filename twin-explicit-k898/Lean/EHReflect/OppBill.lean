import EHReflect.OppOdds

/-! A geometric polynomial majorizes the unweighted rank test. Its doubled logarithmic mass costs two extra powers of the degree. -/
noncomputable section
namespace EHReflect.Resolution.Alternate
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open scoped ContDiff

open Path Short Moments Weighted Separate Leibniz Geo 

theorem doubled {M : ℕ} (hm : 2 ≤ M) (n : ℕ) :
    ((2:ℝ)^(n+1) / (n+1).factorial)*(∫ t, Geo.probe M t ∂simplex n 1) ≤ 18*(M:ℝ)^3 := by
  let a := ∫ x, geom M x ∂unitMeasure
  have hp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have ha : 0 ≤ a := geomNonneg M
  have h₁ := Real.pow_div_factorial_le_exp (2*a) (by positivity) n
  have h₂ : Real.exp a ≤ 3*(M:ℝ) := by
    apply (Real.exp_le_exp.mpr (logCost hm)).trans
    rw [Real.exp_add,Real.exp_log hp]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_d9]) hp.le
  have h₃ : Real.exp (2*a) ≤ (3*(M:ℝ))^2 := by
    rw [two_mul,Real.exp_add,← sq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h₂ 2
  have h₄ : (n.factorial:ℝ) ≤ (n+1).factorial := by exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  have h₅ := (div_le_div_of_nonneg_left (by positivity : 0 ≤ (2*a)^n) (by positivity) h₄).trans
    (h₁.trans h₃)
  apply (mul_le_mul_of_nonneg_left (probeSimplex M n) (by positivity :
    0 ≤ ((2:ℝ)^(n+1) / (n+1).factorial))).trans
  convert (mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ 2*(M:ℝ))) using 1
  · rw [pow_succ,mul_pow]
    unfold a
    ring
  · ring

def oddRanks (a : ℕ) := (range (2^a)).filter fun n => Odd (n+1)

def item (L a n : ℕ) (c : Parts → ℝ) := ((2:ℝ)^(n+1) / (n+1).factorial) *
  (∫ t, c t * Geo.probe (Speed.length L a) t ∂simplex n 1)

def bill (L a : ℕ) (c : Parts → ℝ) := 64*∑ n ∈ oddRanks a, item L a n c

variable {m L a G q : ℕ} {v : Ultrafilter ℕ} {S : ℕ → ℕ} {c : Parts → ℝ}

theorem Budget.amount (b : Budget m L a G q) (h : Data v S m c) :
    bill L a c ≤ 1/4 := by
  let M := Speed.length L a
  let B := Four.dy q * (18*(M:ℝ)^3)
  have hb : 0 ≤ B := by have := Four.dy_pos q; unfold B; positivity
  have he : ∑ n ∈ oddRanks a, item L a n c ≤ ∑ _n ∈ range (2^a), B := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show oddRanks a ⊆ range (2^a) from filter_subset _ _)
      (fun _ _ _ => hb))
    apply sum_le_sum
    intro n hn
    obtain ⟨hn,ho⟩ := mem_filter.mp hn
    have ht := b.probe h (mem_range.mp hn) ho
    unfold item
    apply (mul_le_mul_of_nonneg_left ht
      (by positivity : 0 ≤ ((2:ℝ)^(n+1) / (n+1).factorial))).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (doubled (orderLarge _) n) (Four.dy_pos q).le
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at he
  apply (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 64)).trans
  have hu := (up2 64 6 (by norm_num) (by norm_num)).mul
    ((up2Pow a).mul ((upDy q).mul ((up2 18 5 (by norm_num) (by norm_num)).mul
      ((orderBound (L+a+2)).pow 3))))
  exact hu.le (show Down 2 (1/4) (-2) by constructor <;> norm_num)
    (by have := b.total; norm_num only [Nat.cast_ofNat];omega)

#print axioms doubled
#print axioms Budget.amount

end EHReflect.Resolution.Alternate
