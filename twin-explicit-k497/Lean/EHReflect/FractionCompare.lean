import EHReflect.FractionPositive

/-! Control the perturbation of a real square and of the probability form by a uniform error. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

def loss (M ε : ℝ) := ε*(2*M+ε)

structure Close (s M ε : ℝ) (p g : ℝ → ℝ) : Prop where
  cap : 0 ≤ M
  eps : 0 ≤ ε
  size : ∀ x ∈ Icc 0 s, |g x| ≤ M
  diff : ∀ x ∈ Icc 0 s, |p x-g x| ≤ ε

variable {s M ε x y : ℝ} {p g : ℝ → ℝ}

theorem lossNN (hM : 0 ≤ M) (he : 0 ≤ ε) : 0 ≤ loss M ε := by unfold loss;positivity

theorem product_error {a b c d : ℝ} (hM : 0 ≤ M) (he : 0 ≤ ε)
    (ha : |a-c| ≤ ε) (hb : |b-d| ≤ ε) (hc : |c| ≤ M) (hd : |d| ≤ M) :
    |a*b-c*d| ≤ loss M ε := by
  have hl : |b| ≤ ε+M := by
    have h := abs_sub_le b d 0
    rw [sub_zero,sub_zero] at h
    exact h.trans (add_le_add hb hd)
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul ha hl (abs_nonneg _) he)
    (mul_le_mul hc hb (abs_nonneg _) hM)).trans_eq (by unfold loss;ring)

theorem abs_mean {f : ℝ → ℝ} (hs : 0 ≤ s) (hu : s ≤ 1)
    (hl : 0 ≤ M) (hv : ∀ x ∈ Icc 0 s, |f x| ≤ M) :
    |∫ x in (0:ℝ)..s, f x| ≤ M := by
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=s) (C:=M) (f:=f)
    (fun x hx => by rw [Real.norm_eq_abs];rw [uIoc_of_le hs] at hx;exact hv x ⟨hx.1.le,hx.2⟩)
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hs] at he
  exact he.trans (mul_le_of_le_one_right hl hu)

theorem Close.mean (h : Close s M ε p g) (hs : 0 ≤ s) (hu : s ≤ 1)
    (hp : Continuous p) (hg : Continuous g) :
    (∫ x in (0:ℝ)..s, g x)^2 ≤ (∫ x in (0:ℝ)..s, p x)^2 + loss M ε := by
  have hd : |(∫ x in (0:ℝ)..s, p x)-(∫ x in (0:ℝ)..s, g x)| ≤ ε := by
    rw [← intervalIntegral.integral_sub (hp.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    exact abs_mean hs hu h.eps h.diff
  have hi := abs_mean hs hu h.cap h.size
  have hv := product_error h.cap h.eps hd hd hi hi
  linarith only [(abs_le.mp hv).1]

theorem Close.nextStep (h : Close s M ε p g) (hx : 0 ≤ x) :
    Close (s-x) (2*M) (2*ε) (stepDiff p x) (stepDiff g x) := by
  refine ⟨mul_nonneg (by norm_num) h.cap,mul_nonneg (by norm_num) h.eps,?_,?_⟩
  · intro t ht
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (h.size t ⟨ht.1,by linarith [ht.2]⟩)
      (h.size (t+x) ⟨add_nonneg ht.1 hx,by linarith [ht.2]⟩))
  intro t ht
  rw [stepDiff,stepDiff,show p t-p (t+x)-(g t-g (t+x)) =
    p t-g t-(p (t+x)-g (t+x)) by ring,two_mul]
  exact (abs_sub _ _).trans (add_le_add (h.diff t ⟨ht.1,by linarith [ht.2]⟩)
    (h.diff (t+x) ⟨add_nonneg ht.1 hx,by linarith [ht.2]⟩))

#print axioms product_error
#print axioms abs_mean
#print axioms Close.mean
#print axioms Close.nextStep
end EHReflect.Fractional
