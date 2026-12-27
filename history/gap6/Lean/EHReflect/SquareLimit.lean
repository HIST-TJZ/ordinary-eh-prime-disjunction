import EHReflect.KernelSquare
import EHReflect.RoughMass

/-! Uniform upper estimate for a square, valid all the way down to
half the logarithm of the least permitted prime. -/
noncomputable section
namespace EHReflect.Short
open Finset

variable {X w k : ℕ} {U P : Finset ℕ} {B v x : ℝ} {F : ℝ → ℝ}

theorem raw_end (hv : 0 < v) (hF : Ends F) (hx : 1 ≤ x) (P : Finset ℕ) :
    raw v P F x = 0 := by
  apply sum_eq_zero
  intro S _
  rw [hF _ (hx.trans (le_add_of_nonneg_right (part_nn hv _))),mul_zero]

theorem diagTerm_le (hu : Primes U) (v : ℝ) (P : Finset ℕ) (F : ℝ → ℝ) :
    diagTerm v P F U ≤ 1/(val U:ℝ) * (raw v (P \ U) F (part v (val U)))^2 := by
  have ht : 0 < (val U:ℝ) := by exact_mod_cast val_pos hu
  rw [diagTerm,mul_pow,← mul_assoc,← sq_abs (coeff U),coeff_abs]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_right (tot_le hu) (sq_nonneg _)).trans
    (le_of_eq (by field_simp; ring))

theorem square_roughTags (hv : 0 < v) (hF : Ends F) (X w : ℕ) :
    squareKernel v (large X w) F = ∑ U ∈ roughTags X w v, diagTerm v (large X w) F U := by
  rw [square_diag (prime_large X w)]
  symm
  apply sum_subset (filter_subset _ _)
  intro U hU he
  have hh : v < Real.log (val U) := lt_of_not_ge fun h => he (mem_filter.mpr ⟨hU,h⟩)
  have hx : 1 ≤ part v (val U) := (one_le_div hv).mpr hh.le
  rw [diagTerm,raw_end hv hF hx,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]

def sqConst (B : ℝ) := 4*(484*B)^2

theorem Window.square_bound (h : Window X w) (hv : 1 ≤ v) (hv' : v ≤ Real.log X)
    (hl : Real.log w ≤ 2*v) (hF : Ends F) (hc : SmoothCost (k+4) B F) :
    v * squareKernel v (large X w) F ≤ sqConst B * Real.log w := by
  have hv₀ := zero_lt_one.trans_le hv
  have hw₀ := zero_lt_one.trans_le h.lower
  let A := 484*B*Real.log w / v
  have hh : squareKernel v (large X w) F ≤
      (∑ U ∈ roughTags X w v, 1/(val U:ℝ)) * A^2 := by
    rw [square_roughTags hv₀ hF,sum_mul]
    apply sum_le_sum
    intro U hU
    obtain ⟨hu,ht⟩ := rough_mem.mp hU
    have hp : Primes U := fun _ he => prime_large X w _ (hu he)
    have ha := h.marked_bound hu (ht.trans hv') hv hv' hF hc (part_nn hv₀ (val U))
    refine (diagTerm_le hp v _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((le_div_iff₀' hv₀).mpr ha) 2
  refine (mul_le_mul_of_nonneg_left hh hv₀.le).trans ?_
  have hm := (le_div_iff₀ hw₀).mpr (rough_weight h hv hl)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hm (sq_nonneg A)) hv₀.le).trans ?_
  unfold sqConst A
  exact le_of_eq (by field_simp; ring)

#print axioms Window.square_bound
end EHReflect.Short
