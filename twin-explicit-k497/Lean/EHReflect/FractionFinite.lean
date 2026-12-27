import EHReflect.FractionDepth

/-! A finite-rank bound with a polynomial approximant and a removable error. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

variable {u s M ε : ℝ} {p g F : ℝ → ℝ} {m n : ℕ}

theorem gated (hu : 0 < u) (hs : 0 < s) (hu' : s ≤ 1) (hF : ProfileTest F)
    (hp : Span n p) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ h ∈ Ioo (0:ℝ) s, total m u (s-h) (stepDiff F h) ≤ child s p p h + C) :
    (∫ x in (0:ℝ)..s, restRank m u s F x) ≤ (∫ x in (0:ℝ)..s, child s p p x) + s*C := by
  have hi := (hp.split hs hp.cont).1
  have hi' : IntervalIntegrable (fun _ => C) volume 0 s := continuous_const.intervalIntegrable _ _
  have he : (∫ x in (0:ℝ)..s, child s p p x+C) =
      (∫ x in (0:ℝ)..s, child s p p x) + s*C := by
    rw [intervalIntegral.integral_add hi hi',intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rw [← he]
  apply intervalIntegral.integral_mono_on_of_le_Ioo hs.le (restRank_int hu hs.le hu' hF m) (hi.add hi')
  intro x hx
  rw [restRank,sieveGate]
  split
  · exact h x hx
  · exact add_nonneg (((hp.mono (Nat.le_succ n)).down x).positive
      (sub_nonneg.mpr hx.2.le)) hC

theorem baseGate (h : Close s M ε p g) (hs : 0 < s) (hu' : s ≤ 1)
    (hp : Continuous p) (hd : ∀ x, HasDerivAt F (g x) x) (hg : Continuous g) (u : ℝ) :
    sieveGate u s ((F 0-F s)^2) ≤ (∫ x in (0:ℝ)..s, p x)^2 + s*loss M ε := by
  apply le_trans _ (h.baseCost hs.le hu' hp hg)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hg.intervalIntegrable _ _),
    sieveGate]
  split
  · exact (sub_sq_comm _ _).le
  exact sq_nonneg _

theorem finite (hu : 0 < u) (hs : 0 < s) (hu' : s ≤ 1) (hF : ProfileTest F)
    (hd : ∀ x, HasDerivAt F (g x) x) (hg : Continuous g) (hp : Span n p)
    (h : Close s M ε p g) (m : ℕ) :
    total m u s F ≤ form s p p + 5^m*loss M ε := by
  induction m generalizing s M ε p g F with
  | zero =>
    have h₀ : total 0 u s F = 0 := by simp [total,rankTotal]
    rw [h₀,pow_zero,one_mul]
    exact add_nonneg (hp.positive hs.le) (lossNN h.cap h.eps)
  | succ m ih =>
    have h₀ : 0 ≤ 5^m*loss (2*M) (2*ε) :=
      mul_nonneg (by positivity) (lossNN (mul_nonneg (by norm_num) h.cap)
        (mul_nonneg (by norm_num) h.eps))
    apply le_of_mul_le_mul_left _ hs
    rw [splitRank hu hs hu' hF,mul_add s,hp.square hs]
    apply tilted_add hs.le h.cap h.eps (baseGate h hs hu' hp.cont hd hg u)
    refine gated hu hs hu' hF hp h₀ ?_
    intro x hx
    exact ih (sub_pos.mpr hx.2) ((sub_le_self s hx.1.le).trans hu')
      (hF.step hx.1.le) (stepDiff_deriv hd x) (stepDiff_continuous hg x)
      ((hp.mono (Nat.le_succ n)).down x) (h.nextStep hx.1.le)

#print axioms gated
#print axioms baseGate
#print axioms finite
end EHReflect.Fractional
