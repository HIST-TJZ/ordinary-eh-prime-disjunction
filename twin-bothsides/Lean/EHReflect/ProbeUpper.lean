import EHReflect.ShieldBound

/-! Comparison with the common product measure of prime prefixes. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit Filter Topology MeasureTheory

variable {X k : ℕ} {f g : Parts → ℝ} {C b δ η : ℝ} {o : Mode}

theorem probe_mono (hl : 0 < Real.log X)
    (h : ∀ x : Parts, x.length = k → inBox x → f x ≤ g x) :
    probe X k f ≤ probe X k g := by
  apply sum_le_sum
  intro l hw
  obtain ⟨h₁,h₂⟩ := digit_box hl hw
  exact mul_le_mul_of_nonneg_left (h _ h₁ h₂) (probeWt_nn _ _)

theorem probe_mul (X k : ℕ) (C : ℝ) (f : Parts → ℝ) :
    probe X k (fun x => C * f x) = C * probe X k f := by
  rw [probe,probe,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem probe_upper (hl : 0 < Real.log X)
    (h : ∀ x : Parts, x.length = k → inBox x → f x ≤ C * g x) :
    probe X k f ≤ C * probe X k g := by
  rw [← probe_mul]
  exact probe_mono hl h

theorem probe_nn (h : ∀ x, 0 ≤ f x) (X k : ℕ) : 0 ≤ probe X k f :=
  sum_nonneg fun _ _ => mul_nonneg (probeWt_nn _ _) (h _)

theorem top_plus_limit (he : OrdinaryEH) (k : ℕ) (hc : Continuous g) (hh : OnFace g)
    (η : ℝ) :
    Tendsto (fun X => probe X k (fun x => g (topUp x)+η)) atTop
      (𝓝 ((∫ t, g t ∂simplex k 1) + η)) := by
  have hi := (continuous_STest (hc.comp topUp_cont) k).cube_integrable
  have ht := probe_limit he k ((hc.comp topUp_cont).add (continuous_const (y:=η)))
  rw [integral_add hi (integrable_const _),integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at ht
  rw [← top_integral k hc hh]
  exact ht

#print axioms top_plus_limit
end EHReflect.Arithmetic
