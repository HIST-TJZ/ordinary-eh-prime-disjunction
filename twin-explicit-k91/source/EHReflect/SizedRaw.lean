import EHReflect.MirrorConclusion

/-! When the allowed logarithmic scale tends to infinity, only the first derivative affects the leading bound. -/
noncomputable section
namespace EHReflect.Resolution.SizedLimit
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Tower Tilt
open scoped ContDiff

variable {X w : ℕ} {U : Finset ℕ} {B D₁ x v : ℝ} {F : ℝ → ℝ}

def cap (D₁ : ℝ) := 4 * (22*(1+D₁))^2

theorem marked (h : Window X w) (hu : U ⊆ large X w)
    (hl : Real.log (val U) ≤ Real.log X) (hv : 1 ≤ v) (hv' : v ≤ Real.log X)
    (hF : Ends F) (hc : SmoothCost 6 B F) (hd : SmoothCost 1 D₁ F)
    (hB : 66*B ≤ v) (hx : 0 ≤ x) :
    v * |raw v (large X w \ U) F x| ≤ 22*(1+D₁)*Real.log w := by
  have hp : Primes (large X w \ U) := fun p e => prime_large _ _ p (mem_sdiff.mp e).1
  have h₀ := zero_lt_one.trans_le hv
  have hh := raw_main (k:=0) hv hv' hp hF hc hx
  have he := harm_le h₀ hx hd.down.bound X (large X w \ U)
  let P := large X w \ U
  have hb : |v * raw v P F x + harm v X P (deriv F) x| ≤ mass X P := by
    apply le_of_mul_le_mul_left _ h₀
    exact hh.trans (mul_le_mul_of_nonneg_right hB (mass_nn _ _))
  have ht : v * |raw v P F x| ≤ (1+D₁)*mass X P := by
    have hi := abs_sub (v * raw v P F x + harm v X P (deriv F) x)
      (harm v X P (deriv F) x)
    rw [add_sub_cancel_right,abs_mul,abs_of_pos h₀] at hi
    rw [add_mul,one_mul]
    exact hi.trans (add_le_add hb he)
  have hn := hd.nn
  exact ht.trans ((mul_le_mul_of_nonneg_left (h.mass_extra hu hl)
    (by positivity : 0 ≤ 1+D₁)).trans_eq (by ring))

theorem square (h : Window X w) (hv : 1 ≤ v) (hv' : v ≤ Real.log X)
    (hl : Real.log w ≤ 2*v) (hF : Ends F) (hc : SmoothCost 6 B F)
    (hd : SmoothCost 1 D₁ F) (hB : 66*B ≤ v) :
    v * squareKernel v (large X w) F ≤ cap D₁ * Real.log w := by
  have hv₀ := zero_lt_one.trans_le hv
  have hw₀ := zero_lt_one.trans_le h.lower
  let A := 22*(1+D₁)*Real.log w / v
  have hh : squareKernel v (large X w) F ≤
      (∑ U ∈ roughTags X w v, 1/(val U:ℝ)) * A^2 := by
    rw [square_roughTags hv₀ hF,sum_mul]
    apply sum_le_sum
    intro U hU
    obtain ⟨hu,ht⟩ := rough_mem.mp hU
    have hp : Primes U := fun _ he => prime_large X w _ (hu he)
    have ha := marked h hu (ht.trans hv') hv hv' hF hc hd hB (part_nn hv₀ (val U))
    refine (diagTerm_le hp v _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((le_div_iff₀' hv₀).mpr ha) 2
  refine (mul_le_mul_of_nonneg_left hh hv₀.le).trans ?_
  have hm := (le_div_iff₀ hw₀).mpr (rough_weight h hv hl)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hm (sq_nonneg A)) hv₀.le).trans ?_
  unfold cap A
  exact le_of_eq (by field_simp; ring)

#print axioms marked
#print axioms square

end EHReflect.Resolution.SizedLimit
