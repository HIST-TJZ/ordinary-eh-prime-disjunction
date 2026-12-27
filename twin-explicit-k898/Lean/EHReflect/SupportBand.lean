import EHReflect.SupportMass

/-! A marked coordinate x contributes (x/f)^4. The next profile is still supported below one before rescaling. -/
noncomputable section
namespace EHReflect.Resolution.Support
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

variable {u v s x B f D : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem step_ends (he : Ends F) (hx : 0 < x) :
    Ends (quotientStep F x) := by
  intro t ht
  rw [quotientStep,stepDiff,he t ht,he _ (ht.trans (le_add_of_nonneg_right hx.le)),
    sub_self,zero_div]

theorem step (hf : 0 < f) (hx : 0 < x) (F : ℝ → ℝ) (l : Parts) :
    testFour (rescale f F) (x::l) = (x/f)^4 *
      testFour (rescale f (quotientStep F (x/f))) l := by
  have he : stepDiff (rescale f F) x =
      fun v => (x/f)*rescale f (quotientStep F (x/f)) v := by
    funext v
    rw [rescale,quotientStep,mul_div_cancel₀ _ (div_pos hx hf).ne',stepDiff,stepDiff,
      rescale,rescale,add_div]
  rw [testFour,Q_step,he,Q,diff_mul,mul_pow]
  rfl

theorem cut (hu : 0 < u) (huv : u ≤ v) (hf : 0 < f) (hs : s ≤ 1)
    (hh : ProfileTest F) (m : ℕ) :
    cost m u f s F = cost m v f s F + band m u v f s F :=
  rankTotal_cut (mul_pos hf hu) (mul_le_mul_of_nonneg_left huv hf.le) hs
    (scaled hf hh).four _ _

theorem estimate (hh : ProfileTest F) (hf : 0 < f)
    (hu : 0 < u) (huv : u ≤ v) (hvs : f*v < s) (hs : s ≤ 1) (hD : 0 ≤ D)
    (hnext : ∀ x ∈ Ioc (f*u) (f*v), ∀ j,
      cost j u f (s-x) (quotientStep F (x/f)) ≤ D)
    (m : ℕ) : band m u v f s F ≤ 9/8 * D * v^4 := by
  have hv := hu.trans_le huv
  have hu' := mul_pos hf hu
  cases m with
  | zero =>
    simp only [band,bandTotal,rankTotal,range_zero,sum_empty]
    positivity
  | succ m =>
    rw [show 9/8*D*v^4=f*v*(9/8*D*v^3/f) by field_simp;ring]
    apply band_bound hu' (mul_le_mul_of_nonneg_left huv hf.le) hvs hs
      (scaled hf hh).four (testFour_nn _) (Q_pow_symm _ _) (fun _ => zero_le_one) m
      (by positivity)
    intro x hx
    have hxp := hu'.trans hx.1
    have he := rankTotal_scale m (f*u) (s-x) 1 ((x/f)^4) (fun _ => 1)
      (testFour (rescale f (quotientStep F (x/f))))
    simp only [one_mul] at he
    have h₁ : (fun l => testFour (rescale f F) (x::l)) =
        fun l => (x/f)^4 * testFour (rescale f (quotientStep F (x/f))) l :=
      funext (step hf hxp _)
    rw [h₁,he]
    apply (mul_le_mul_of_nonneg_left (hnext x hx m) (show 0 ≤ (x/f)^4 by positivity)).trans
    have hp := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_pos hxp hf).le ((div_le_iff₀' hf).mpr hx.2) 3)
      (show 0 ≤ D*(x/f) by positivity)
    have h₀ : 0 ≤ D*(x/f)*v^3 := by positivity
    rw [show x * (9/8*D*v^3/f) = 9/8*(D*(x/f)*v^3) by ring]
    linarith only [hp,h₀]

#print axioms step
#print axioms cut
#print axioms estimate

end EHReflect.Resolution.Support
