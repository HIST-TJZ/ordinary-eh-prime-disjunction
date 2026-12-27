import EHReflect.ShiftStripe

/-! Integrated differences on a cube, with one selected denominator removed. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter

def cubeAbs (n : ℕ) (u : ℝ) (F : ℝ → ℝ) :=
  ∫ l, density u l * absQ F l ∂cube n

def innerDiff (u : ℝ) (G : ℝ → ℝ) (p : ℝ × Parts) :=
  density u p.2 * |diff p.2 G p.1|

variable {u D : ℝ} {G : ℝ → ℝ}

theorem diff_product_L1 (hu : 0 < u) (hg : ProfileTest G) (n : ℕ) :
    Integrable (innerDiff u G) (unitMeasure.prod (cube n)) := by
  have hm : Measurable (innerDiff u G) :=
    ((density_meas u).comp measurable_snd).mul
      (continuous_abs.measurable.comp (mdiff measurable_snd hg.meas measurable_fst))
  obtain ⟨B,_,hB⟩ := hg.bd
  apply (integrable_const ((1/u)^n * (2^n * B))).mono' hm.aestronglyMeasurable
  have hx : ∀ᵐ p ∂unitMeasure.prod (cube n), p.1 ∈ Ioo (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hl : ∀ᵐ p ∂unitMeasure.prod (cube n), p.2.length = n ∧ inBox p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (cube_box n)
  filter_upwards [hx,hl] with p h₁ h₂
  rw [innerDiff,Real.norm_eq_abs,abs_mul,abs_abs,abs_of_nonneg (density_nonneg hu _),← h₂.1]
  exact mul_le_mul (density_bound hu _) (diff_box_bound hB h₂.2 h₁.1.le)
    (abs_nonneg _) (by positivity)

theorem Stripe.integrated_diff (hu : 0 < u) (hu' : u ≤ 1) (hg : Stripe G D) (n : ℕ) :
    (∫ x, ∫ l, innerDiff u G (x,l) ∂cube n ∂unitMeasure) ≤
    (2*Real.log (1/u))^n * D := by
  have hi := diff_product_L1 hu hg.profile n
  rw [integral_integral_swap (f:=fun x l => innerDiff u G (x,l)) hi]
  refine (integral_mono_ae hi.integral_prod_right
    ((density_test hu n).cube_integrable.mul_const (2^n * D)) ?_).trans ?_
  · filter_upwards [cube_box n] with l hl
    simp only [innerDiff,integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (density_nonneg hu l)
    simpa only [add_zero,hl.1] using hg.diff_L1 hl.2 (le_refl (0:ℝ))
  · rw [integral_mul_const,density_cube hu hu',mul_pow]
    exact le_of_eq (by ring)

theorem Stripe.cube_step_at (hu : 0 < u) (hg : Stripe G D) (n : ℕ)
    {B : ℝ} (hB : ∀ G, Stripe G D → cubeAbs n u (timesId G) ≤ B)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (∫ l, density u (x::l) * absQ (timesId G) (x::l) ∂cube n) ≤
      densityAtom u x * (B+B) + (∫ l, innerDiff u G (x,l) ∂cube n) := by
  have ht := ((density_test hu _).mul (hg.scaled.absQ_test (n+1))).cons hx
  have ht₁ := ((density_test hu _).mul (hg.scaled.absQ_test n)).cube_integrable
  have ht₂ := ((density_test hu _).mul ((hg.shift hx.1).scaled.absQ_test n)).cube_integrable
  have ht₃ : Integrable (fun l => innerDiff u G (x,l)) (cube n) := by
    have hi := ((density_test hu _).mul ((hg.profile.translate hx.1).absQ_test n)).cube_integrable
    simpa only [innerDiff,absQ,Q_translate] using hi
  have hnn : 0 ≤ densityAtom u x := by simpa [density] using density_nonneg hu [x]
  have hi₁₂ := (ht₁.add ht₂).const_mul (densityAtom u x)
  refine (integral_mono ht.cube_integrable (hi₁₂.add ht₃) ?_).trans ?_
  · intro l
    simp only [Pi.add_apply,density_cons,innerDiff]
    have hnn' := density_nonneg hu l
    have hx' : densityAtom u x * x ≤ 1 := by
      unfold densityAtom sieveGate
      split
      · next h => have : 0 < x := hu.trans h; field_simp
      · simp
    have h₁ := mul_le_mul_of_nonneg_left (absQ_timesId G hx.1 l) (mul_nonneg hnn hnn')
    have h₂ := mul_le_mul_of_nonneg_right hx'
      (show 0 ≤ density u l * |diff l G x| from mul_nonneg hnn' (abs_nonneg _))
    linarith only [h₁,h₂]
  · simp only [Pi.add_apply] at hi₁₂ ⊢
    rw [integral_add hi₁₂ ht₃,integral_const_mul,integral_add ht₁ ht₂]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hB G hg)
      (hB _ (hg.shift hx.1))) hnn) le_rfl

theorem Stripe.cube_step (hu : 0 < u) (hu' : u ≤ 1) (hg : Stripe G D) (n : ℕ)
    {B : ℝ} (hB : ∀ G, Stripe G D → cubeAbs n u (timesId G) ≤ B) :
    cubeAbs (n+1) u (timesId G) ≤
      Real.log (1/u) * (B+B) + (2*Real.log (1/u))^n * D := by
  have ht := ((density_test hu _).mul (hg.scaled.absQ_test (n+1)))
  have h₁ := (densityAtom_test hu).integrable.mul_const (B+B)
  have h₂ := (diff_product_L1 hu hg.profile n).integral_prod_left
  rw [cubeAbs,ht.cube_split]
  refine (integral_mono_ae ht.cube_prod.integral_prod_left (h₁.add h₂) ?_).trans ?_
  · unfold unitMeasure
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hg.cube_step_at hu n hB ⟨hx.1.le,hx.2.le⟩
  · simp only [Pi.add_apply]
    rw [integral_add h₁ h₂,integral_mul_const,densityAtom_int hu hu']
    exact add_le_add le_rfl (hg.integrated_diff hu hu' n)

theorem Stripe.cube_first (hu : 0 < u) (hu' : u ≤ 1) (hg : Stripe G D) (n : ℕ) :
    cubeAbs (n+1) u (timesId G) ≤ ((n:ℝ)+1)*(2*Real.log (1/u))^n * D := by
  induction n generalizing G with
  | zero =>
    have h₀ : ∀ G, Stripe G D → cubeAbs 0 u (timesId G) ≤ 0 := by
      intro F _
      simp [cubeAbs,cube,density,absQ,Q,diff_nil,timesId]
    simpa using hg.cube_step hu hu' 0 h₀
  | succ n ih =>
    apply (hg.cube_step hu hu' (n+1) (fun _ h => ih h)).trans
    rw [Nat.cast_succ,pow_succ]
    exact le_of_eq (by ring)

#print axioms Stripe.cube_first
end EHReflect
