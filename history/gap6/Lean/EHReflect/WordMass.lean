import EHReflect.Words

/-! The mass identity is a consequence of the simplex constraint alone. -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset

theorem coord_sum (l : Parts) :
    (∑ i ∈ range l.length, l.getD i 0) = l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.length_cons,sum_range_succ',List.getD_cons_succ,List.getD_cons_zero,ih,
      List.sum_cons,add_comm]

theorem mon_unit (n i : ℕ) (l : Parts) : mon (unitWord n i) l = l.getD i 0 := by
  have h (i j : ℕ) (l : Parts) : mon (parent (zeros i) (zeros j) 0) l = l.getD i 0 := by
    induction i generalizing l with
    | zero =>
      simp only [show zeros 0 = [] from rfl,parent,List.nil_append,mon,Nat.zero_add,term_one,mon_zeros,mul_one]
    | succ i ih =>
      rw [show parent (zeros (i+1)) (zeros j) 0 = 0 :: parent (zeros i) (zeros j) 0 by
        simp [parent,zeros,List.replicate_succ],mon,term_zero,one_mul,ih]
      cases l <;> simp
  exact h _ _ l

theorem length_unit {n i : ℕ} (hi : i ∈ range (n+1)) : (unitWord n i).length = n+1 := by
  have := mem_range.mp hi
  simp only [unitWord,parent,zeros,List.length_append,List.length_replicate,List.length_cons]
  omega

theorem weight_unit {n i : ℕ} (hi : i ∈ range (n+1)) :
    weight (unitWord n i) = ((n:ℝ)+1) * n.factorial := by
  rw [weight,unit_grade n i hi,show n+2-1=n+1 by omega,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]

theorem zeros_weight (n : ℕ) : weight (zeros (n+1)) = n.factorial := by
  simp [weight,grade,zeros,List.sum_replicate]

theorem zeros_raw (f : Parts → ℝ) (n : ℕ) : raw f (zeros (n+1)) =
    ∫ l, f l ∂simplex n 1 := by
  simp only [raw,mon_zeros,one_mul,show (zeros (n+1)).length=n+1 by simp [zeros],Nat.add_sub_cancel]

theorem unit_raw (f : Parts → ℝ) {n i : ℕ} (hi : i ∈ range (n+1)) :
    raw f (unitWord n i) = ∫ l, l.getD i 0 * f l ∂simplex n 1 := by
  simp only [raw,mon_unit,length_unit hi,Nat.add_sub_cancel]

theorem AllTests.mass {f : Parts → ℝ} (hf : AllTests f) (N : ℕ) :
    SimplexMass (integralMom f) N := by
  intro n _
  have hi (i : ℕ) (_ : i ∈ range (n+1)) :
      Integrable (fun l => l.getD i 0 * f l) (simplex n 1) :=
    ((hf (n+1)).mark_test i).integrable le_rfl
  have he : (∑ i ∈ range (n+1), ∫ l, l.getD i 0 * f l ∂simplex n 1) =
      ∫ l, f l ∂simplex n 1 := by
    rw [← integral_finset_sum _ (f:=fun i l => l.getD i 0 * f l) hi]
    apply integral_congr_ae
    filter_upwards [simplex_ae n 1] with l hl
    rw [← sum_mul,← hl.1,coord_sum,hl.2.2,one_mul]
  unfold integralMom av
  rw [zeros_weight,zeros_raw,
    sum_congr rfl (fun i h => congrArg₂ (· * ·) (weight_unit (n:=n) (i:=i) h) (unit_raw f h)),
    ← mul_sum,he]
  field_simp
  ring

#print axioms AllTests.mass
end EHReflect.Moments
