import EHReflect.ABudgetCostLarge
noncomputable section
namespace EHReflect.Short
open Finset
variable {X w : ℕ} {v : ℝ}
theorem rough_weight2 (hw : Window X w) (hv : 1 ≤ v) (hl : 1+Real.log w ≤ v) :
    (∑ U ∈ roughTags X w v, 1/(val U:ℝ)) * Real.log w ≤ 2*v := by
  let A := roughTags X w v ×ˢ Icc 1 w
  let g := fun z : Finset ℕ × ℕ => val z.1 * z.2
  have hinj : Set.InjOn g A := by
    intro a ha b hb e
    obtain ⟨ha,h₁⟩ := mem_product.mp ha
    obtain ⟨hb,h₂⟩ := mem_product.mp hb
    exact Prod.ext_iff.mpr (tag_eq (rough_mem.mp ha).1 (rough_mem.mp hb).1 h₁ h₂ e)
  have hpos : ∀ z ∈ A, 0 < g z := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    exact Nat.mul_pos (val_pos (fun _ h => prime_large X w _ ((rough_mem.mp ha).1 h)))
      (mem_Icc.mp hb).1
  have hbound : ∀ z ∈ A, Real.log (g z) ≤ v + Real.log w := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    have hu := rough_mem.mp ha
    have hv' : 0 < (val z.1:ℝ) := by
      exact_mod_cast val_pos (S:=z.1) fun _ h => prime_large X w _ (hu.1 h)
    have hj : 0 < (z.2:ℝ) := by exact_mod_cast (mem_Icc.mp hb).1
    rw [show g z = val z.1*z.2 from rfl,Nat.cast_mul,Real.log_mul hv'.ne' hj.ne']
    exact add_le_add hu.2 (Real.log_le_log hj (by exact_mod_cast (mem_Icc.mp hb).2))
  have hs := reciprocal_log A g hinj hpos (by linarith [hw.lower]) hbound
  have hh : Real.log w ≤ ∑ n ∈ Icc 1 w, 1/(n:ℝ) := by
    simpa only [Nat.floor_natCast,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
      one_div] using log_le_harmonic_floor (w:ℝ) (Nat.cast_nonneg w)
  refine (mul_le_mul_of_nonneg_left hh (sum_nonneg fun _ _ => by positivity)).trans ?_
  refine le_trans ?_ (hs.trans (by linarith))
  rw [sum_mul_sum]
  unfold A g
  rw [sum_product]
  apply sum_le_sum
  intro U _
  apply sum_le_sum
  intro j _
  rw [Nat.cast_mul,div_mul_div_comm,one_mul]


#print axioms rough_weight2
end EHReflect.Short
namespace EHReflect.Resolution.SizedLimit
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Tower Tilt
open scoped ContDiff

variable {X w : ℕ} {U : Finset ℕ} {B D₁ x v : ℝ} {F : ℝ → ℝ}

def cap4half (D₁ : ℝ) := 2 * (4*(1+D₁))^2
theorem square4half (h : Window X w) (hlog : 32≤Real.log w) (hv : 1 ≤ v) (hv' : v ≤ Real.log X)
    (hl : 1+Real.log w ≤ v) (hF : Ends F) (hc : SmoothCost 6 B F)
    (hd : SmoothCost 1 D₁ F) (hB : 66*B ≤ v) :
    v * squareKernel v (large X w) F ≤ cap4half D₁ * Real.log w := by
  have hv₀ := zero_lt_one.trans_le hv
  have hw₀ := zero_lt_one.trans_le h.lower
  let A := 4*(1+D₁)*Real.log w / v
  have hh : squareKernel v (large X w) F ≤
      (∑ U ∈ roughTags X w v, 1/(val U:ℝ)) * A^2 := by
    rw [square_roughTags hv₀ hF,sum_mul]
    apply sum_le_sum
    intro U hU
    obtain ⟨hu,ht⟩ := rough_mem.mp hU
    have hp : Primes U := fun _ he => prime_large X w _ (hu he)
    have ha := marked4 h hlog hu (ht.trans hv') hv hv' hF hc hd hB (part_nn hv₀ (val U))
    refine (diagTerm_le hp v _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((le_div_iff₀' hv₀).mpr ha) 2
  refine (mul_le_mul_of_nonneg_left hh hv₀.le).trans ?_
  have hm := (le_div_iff₀ hw₀).mpr (rough_weight2 h hv hl)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hm (sq_nonneg A)) hv₀.le).trans ?_
  unfold cap4half A
  exact le_of_eq (by field_simp; ring)


#print axioms square4half
end EHReflect.Resolution.SizedLimit
