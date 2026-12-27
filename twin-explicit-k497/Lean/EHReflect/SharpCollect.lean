import EHReflect.SharpInject
import EHReflect.SharpRaw
import EHReflect.SharpSlope

/-! Sum the second factor using the unique harmonic representation and a single quadrature remainder. -/
noncomputable section
namespace EHReflect.Resolution.Sharp
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

variable {X w : ℕ} {v B : ℝ} {F : ℝ → ℝ}

theorem mass_sum (hw : Window X w) (hv : 1 ≤ v) (hx : v ≤ Real.log X)
    (hl : Real.log w ≤ 2*v) :
    ∑ U ∈ roughTags X w v, 1/(Short.val U:ℝ)*Short.mass X (large X w \ U) ≤ 88*v := by
  have hh := rough_weight hw hv hl
  calc
    _ ≤ ∑ U ∈ roughTags X w v, 1/(Short.val U:ℝ)*(22*Real.log w) := by
      apply sum_le_sum
      intro U hU
      obtain ⟨hu,ht⟩ := rough_mem.mp hU
      exact mul_le_mul_of_nonneg_left (hw.mass_extra hu (ht.trans hx)) (by positivity)
    _ ≤ _ := by rw [← sum_mul];linarith only [hh]

theorem full_harmonic (hv : 1 ≤ v) (hx : v ≤ Real.log X) (he : Ends F)
    (h : SmoothCost 6 B F) (hf : F 0 = 1) :
    -harm v X ∅ (deriv F) 0 ≤ v+3*B := by
  have hh := rem_bound (k:=4) hv hx he h (le_refl 0)
  rw [rem,hf,mul_one] at hh
  linarith only [(abs_le.mp hh).1]

theorem debit_sum (hw : Window X w) (hv : 1 ≤ v) (hx : v ≤ Real.log X)
    (hl : Real.log w ≤ 2*v) (he : Ends F) (h : SmoothCost 6 B F)
    (hf : F 0 = 1) (hg : ∀ x, deriv F x ≤ 0) (hb : 660000*B ≤ v) :
    ∑ U ∈ roughTags X w v, 1/(Short.val U:ℝ)*debit v X (large X w) F U ≤
      (1009/1000)*v := by
  have hv' := zero_lt_one.trans_le hv
  have hm := unroll_le (T:=roughTags X w v) (prime_large X w)
    (fun _ hu => (rough_mem.mp hu).1) hv' hx hg (he.down (k:=5) h)
  have hh := hm.trans (full_harmonic hv hx he h hf)
  have hr := mass_sum hw hv hx hl
  simp only [debit,mul_add,sum_add_distrib]
  apply (add_le_add hh (le_refl _)).trans
  simp_rw [mul_left_comm (1/(_ : ℝ)) eps,← mul_sum]
  unfold eps
  linarith only [hb,hr,hv']

theorem square (hw : Window X w) (hv : 1 ≤ v) (hx : v ≤ Real.log X)
    (hl : Real.log w ≤ 2*v) (he : Ends F) (h : SmoothCost 6 B F)
    (hf : F 0 = 1) (hg : ∀ x, deriv F x ≤ 0)
    (hs : ∀ x, |deriv F x| ≤ 2) (hb : 660000*B ≤ v) :
    v*squareKernel v (large X w) F ≤ (101/50)*D X w := by
  have hv' := zero_lt_one.trans_le hv
  have heps : 0 ≤ 2+eps := by norm_num [eps]
  apply le_of_mul_le_mul_left _ hv'
  rw [← mul_assoc,← sq,square_roughTags hv' he]
  have hi := sum_le_sum (s:=roughTags X w v) (fun U hU =>
    diagonal hv hx (prime_large X w) he h hg hs hb (rough_mem.mp hU).1)
  rw [← mul_sum,← mul_sum] at hi
  apply hi.trans
  apply (mul_le_mul_of_nonneg_left (debit_sum hw hv hx hl he h hf hg hb)
    (mul_nonneg heps hw.D_pos.le)).trans
  change (2+eps)*D X w*(1009/1000*v) ≤ _
  unfold eps
  linarith only [mul_nonneg hw.D_pos.le hv'.le]

theorem base_deriv (x : ℝ) :
    deriv baseSieve x = -deriv Real.smoothTransition (1-x) := by
  have hh := ((transition 1).next.1 (1-x)).comp x
    ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x))
  simpa only [baseSieve,Function.comp_def,zero_sub,mul_neg,mul_one] using hh.deriv

theorem base_zero : baseSieve 0 = 1 := Real.smoothTransition.one_of_one_le (by simp)

theorem base_neg (x : ℝ) : deriv baseSieve x ≤ 0 := by
  rw [base_deriv]
  exact neg_nonpos.mpr (monotone_slope _)

theorem base_le (x : ℝ) : |deriv baseSieve x| ≤ 2 := by
  rw [base_deriv,abs_neg]
  exact slope _

#print axioms mass_sum
#print axioms full_harmonic
#print axioms debit_sum
#print axioms square
#print axioms base_deriv
#print axioms base_zero
#print axioms base_neg
#print axioms base_le
end EHReflect.Resolution.Sharp
