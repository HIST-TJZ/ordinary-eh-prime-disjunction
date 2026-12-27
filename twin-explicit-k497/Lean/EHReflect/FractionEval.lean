import EHReflect.FractionSplit

/-! The two beta laws realize the coefficient kernel. The identity is only used for strictly positive total. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

theorem kernelTerm {x y : ℝ} (hs : x+y≠0) (n : ℕ) :
    kernel (term n) x y = symbol n x y := by
  apply mul_left_cancel₀ hs
  rw [kernel,mul_div_cancel₀ _ hs,numerator,value]
  have he : fold (n+1) (fun i j => ((i:ℝ)*u i*v j+tilt*u i*pre j)*term i x*term j y) =
      fold (n+1) (fun i j => (i:ℝ)*u i*v j*term i x*term j y) +
      fold (n+1) (fun i j => tilt*u i*pre j*term i x*term j y) := by
    rw [← fold_add]
    apply fold_congr
    intro i j _
    ring
  rw [he,fold_x n (fun i j => (i:ℝ)*u i*v j*term i x*term j y),
    fold_y n (fun i j => tilt*u i*pre j*term i x*term j y)]
  simp only [Nat.cast_zero,zero_mul,pre,mul_zero,zero_add,← fold_add]
  apply fold_congr
  intro i j _
  rw [pieceStep,Nat.cast_succ,pre]

theorem formTerm {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) (n : ℕ) :
    form s f (term n) = pairTerm s f n := by
  apply intervalIntegral.integral_congr
  intro x _
  exact congrArg (fun a => f x * a) (kernelTerm (by rw [add_sub_cancel];exact hs.ne' : x+(s-x)≠0) _)

theorem kernel_sum {n : ℕ} {F : ℕ → ℝ → ℝ}
    (hc : ∀ i, Continuous (F i)) (x y : ℝ) :
    kernel (fun z => ∑ i ∈ range n, F i z) x y = ∑ i ∈ range n, kernel (F i) x y := by
  induction n with
  | zero => simp [kernel_zero]
  | succ n ih =>
    simp_rw [sum_range_succ]
    rw [kernel_add (continuous_finset_sum _ (fun i _ => hc i)) (hc n),ih]

theorem diffTerm (n : ℕ) (h : ℝ) : stepDiff (term n) h =
    fun x => -1 * (∑ i ∈ range n, term (n-i) h * term i x) := by
  funext x
  rw [stepDiff,term_add,sum_range_succ,Nat.sub_self,term_zero,mul_one]
  simp_rw [mul_comm (term _ x)]
  ring

theorem kernelDiff {x y : ℝ} (hs : x+y ≠ 0) (n : ℕ) (h : ℝ) :
    kernel (stepDiff (term n) h) x y = -delta n h x y := by
  rw [diffTerm,kernel_mul,kernel_sum (F:=fun i z => term (n-i) h * term i z)
    (fun i => continuous_const.mul (termCont _)),neg_one_mul,delta]
  simp_rw [kernel_mul,kernelTerm hs]

theorem formDiff {s h : ℝ} (hs : 0 < s-h) (f : ℝ → ℝ) (n : ℕ) :
    form (s-h) (stepDiff f h) (stepDiff (term n) h) = pairChild s f n h := by
  apply intervalIntegral.integral_congr
  intro x _
  exact congrArg (fun a => stepDiff f h x * a)
    (kernelDiff (by rw [add_sub_cancel];exact hs.ne' : x+(s-h-x)≠0) _ _)

#print axioms kernelTerm
#print axioms formTerm
#print axioms kernel_sum
#print axioms diffTerm
#print axioms kernelDiff
#print axioms formDiff
end EHReflect.Fractional
