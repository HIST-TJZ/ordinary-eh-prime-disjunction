import EHReflect.MarkConclusion

/-! In the fourth moment, a coordinate beyond the support does not double the difference. Assign it weight one. -/
noncomputable section
namespace EHReflect.Resolution.Support
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

def coeff (f x : ℝ) := if f < x then (1:ℝ) else 18
def atom (u f x : ℝ) := densityAtom u x * coeff f x
def measureProd (u f : ℝ) (t : Parts) := (t.map (atom u f)).prod
def price (u f : ℝ) := 18*Real.log (1/u) - 17*Real.log (1/f)

variable {u f s x : ℝ}

theorem atom_pos (hu : 0 < u) (f x : ℝ) : 0 ≤ atom u f x := by
  have ht : 0 ≤ densityAtom u x := by simpa [density] using density_nonneg hu [x]
  exact mul_nonneg ht (by unfold coeff; split <;> norm_num)

theorem atom_top (hu : 0 < u) (f x : ℝ) : atom u f x ≤ 18*(1/u) := by
  have ht : densityAtom u x ≤ 1/u := by simpa [density] using density_bound hu [x]
  rw [mul_comm,atom]
  exact mul_le_mul ht (by unfold coeff; split <;> norm_num)
    (by unfold coeff; split <;> norm_num) (by positivity)

theorem atom_eq (h : u ≤ f) :
    atom u f = fun x => 18*densityAtom u x - 17*densityAtom f x := by
  funext x
  by_cases hh : f < x
  · simp only [atom,coeff,densityAtom,sieveGate,if_pos hh,if_pos (h.trans_lt hh)]
    ring
  simp only [atom,coeff,densityAtom,sieveGate,if_neg hh]
  ring

theorem atom_int (hu : 0 < u) (h : u ≤ f) (ht : f ≤ 1) :
    (∫ x, atom u f x ∂unitMeasure) = price u f := by
  have hf := hu.trans_le h
  rw [atom_eq h,integral_sub ((densityAtom_test hu).integrable.const_mul _)
    ((densityAtom_test hf).integrable.const_mul _),integral_const_mul,integral_const_mul,
    densityAtom_int hu (h.trans ht),densityAtom_int hf ht,price]

theorem price_nn (hu : 0 < u) (h : u ≤ f) (ht : f ≤ 1) : 0 ≤ price u f := by
  rw [← atom_int hu h ht]
  exact integral_nonneg (atom_pos hu f)

theorem prod_cons (u f x : ℝ) (t : Parts) :
    measureProd u f (x::t) = atom u f x * measureProd u f t := by simp [measureProd]

theorem prod_pos (hu : 0 < u) (f : ℝ) (t : Parts) :
    0 ≤ measureProd u f t := by
  induction t with
  | nil => simp [measureProd]
  | cons x t ih =>
    rw [prod_cons]
    exact mul_nonneg (atom_pos hu f x) ih

theorem prod_test (hu : 0 < u) (h : u ≤ f) (k : ℕ) : STest k (measureProd u f) := by
  refine ⟨?_,(18*(1/u))^k,by positivity,?_⟩
  · have ha : Measurable (atom u f) := by
      rw [atom_eq h]
      exact (measurable_const.mul (densityAtom_test hu).meas).sub
        (measurable_const.mul (densityAtom_test (hu.trans_le h)).meas)
    apply parts_by_chart
    intro a hb
    induction a with
    | nil => simp [measureProd]
    | cons x a ih =>
      rw [List.forall_mem_cons] at hb
      simp only [List.map_cons,prod_cons]
      exact (ha.comp hb.1).mul (ih hb.2)
  · intro t hl hb
    rw [abs_of_nonneg (prod_pos hu f t),← hl]
    clear hl hb
    induction t with
    | nil => simp [measureProd]
    | cons x t ih =>
      rw [prod_cons,List.length_cons,pow_succ']
      exact mul_le_mul (atom_top hu f x) ih (prod_pos hu f _) (by positivity)

theorem prod_int (hu : 0 < u) (h : u ≤ f) (ht : f ≤ 1) (n : ℕ) :
    (∫ l, measureProd u f l ∂cube n) = price u f ^ n := by
  induction n with
  | zero => simp [cube,measureProd]
  | succ n ih =>
    rw [(prod_test hu h (n+1)).cube_split]
    simp_rw [prod_cons,integral_const_mul,ih]
    rw [integral_mul_const,atom_int hu h ht,pow_succ']

#print axioms atom_int
#print axioms prod_int

end EHReflect.Resolution.Support
