import EHReflect.FractionMean

/-! Recover both sequences from an integration by parts with vanishing endpoints. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

variable {X d : ℝ → ℝ} {a e : ℝ}

def drift (a : ℝ) (X : ℝ → ℝ) (n : ℕ) (r : ℝ) :=
  ((n:ℝ)+a)*X r^n-((n:ℝ)+1)*X r^(n+1)

theorem momentD (hd : ∀ r, HasDerivAt X (d r) r)
    (hp : ∀ r, HasDerivAt prim (e*(a-X r)*wt r) r)
    (hy : ∀ r, prim r*d r=e*X r*(1-X r)*wt r) (n : ℕ) (r : ℝ) :
    HasDerivAt (fun r => prim r * X r^n) (e*(wt r*drift a X n r)) r := by
  convert (hp r).mul ((hd r).pow n) using 1
  cases n with
  | zero => simp [drift];ring
  | succ n =>
    simp only [drift,Nat.cast_succ,Nat.add_sub_cancel]
    linear_combination -((n:ℝ)+1)*X r^n * hy r

theorem momentRec (hc : Continuous X) (hd : ∀ r, HasDerivAt X (d r) r)
    (hp : ∀ r, HasDerivAt prim (e*(a-X r)*wt r) r)
    (hy : ∀ r, prim r*d r=e*X r*(1-X r)*wt r) (he : e ≠ 0) (n : ℕ) :
    ((n:ℝ)+1)*mean (fun r => X r^(n+1)) = ((n:ℝ)+a)*mean (fun r => X r^n) := by
  have h₁ : Continuous (fun r => ((n:ℝ)+a)*X r^n) := continuous_const.mul (hc.pow _)
  have h₂ : Continuous (fun r => ((n:ℝ)+1)*X r^(n+1)) := continuous_const.mul (hc.pow _)
  have hi : Continuous (drift a X n) := h₁.sub h₂
  have hz : (∫ r in (0:ℝ)..1, wt r*drift a X n r) = 0 := by
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => momentD hd hp hy n r)
      ((continuous_const.mul (wtCont.mul hi)).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul,primOne,primZero,zero_mul,zero_mul,sub_zero] at heq
    exact (mul_eq_zero.mp heq).resolve_left he
  have hv : mean (drift a X n)=0 := by
    unfold mean pdf
    simp_rw [div_mul_eq_mul_div]
    rw [intervalIntegral.integral_div,hz,zero_div]
  change mean (fun r => ((n:ℝ)+a)*X r^n-((n:ℝ)+1)*X r^(n+1))=0 at hv
  rw [mean_sub h₁ h₂,mean_mul,mean_mul] at hv
  exact (sub_eq_zero.mp hv).symm

theorem momentSeq (hc : Continuous X) (hd : ∀ r, HasDerivAt X (d r) r)
    (hp : ∀ r, HasDerivAt prim (e*(a-X r)*wt r) r)
    (hy : ∀ r, prim r*d r=e*X r*(1-X r)*wt r) (he : e ≠ 0) (n : ℕ) :
    mean (fun r => X r^n) = seq a n := by
  induction n with
  | zero => simp [mean_const,seq]
  | succ n ih =>
    rw [seq,← ih,← momentRec hc hd hp hy he n,mul_div_cancel_left₀ _ (by positivity)]

theorem um (n : ℕ) : mean (fun r => U r^n) = u n := by
  have hd (r : ℝ) : HasDerivAt U (-speed r) r := (VD r).const_sub 1
  apply momentSeq (e:=-1) Ucont hd _ _ (by norm_num)
  · intro r
    convert primD r using 1
    unfold U
    ring
  · intro r
    rw [mul_neg,productD,U]
    ring

theorem vm (n : ℕ) : mean (fun r => V r^n) = v n := by
  apply momentSeq (e:=1) Vcont VD _ _ (by norm_num)
  · intro r
    rw [one_mul]
    exact primD r
  · intro r
    rw [one_mul,productD]

#print axioms momentD
#print axioms momentRec
#print axioms momentSeq
#print axioms um
#print axioms vm
end EHReflect.Fractional
