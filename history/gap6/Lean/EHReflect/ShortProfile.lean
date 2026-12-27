import EHReflect.RankUpper
import EHReflect.MixedMain

/-! The differentiability norm is measured after rescaling. The
true support can be smaller than the scale, as for the half weights. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit

def rescale (s : ℝ) (F : ℝ → ℝ) (x : ℝ) := F (x/s)

structure ShortProfile (B s w : ℝ) (F : ℝ → ℝ) : Prop where
  pos : 0 < s
  ends : Ends F
  small : SmoothCost 5 B F
  support : ∀ x, w < x → rescale s F x = 0

variable {B s w t : ℝ} {F : ℝ → ℝ} {X : ℕ}

theorem lower_cost {k : ℕ} (h : SmoothCost (k+1) B F) : SmoothCost k B F := by
  induction k generalizing F with
  | zero => exact ⟨h.cont,h.bound⟩
  | succ k ih =>
    obtain ⟨g,hg,he⟩ := h.2
    exact ⟨h.bound,g,hg,ih he⟩

theorem ShortProfile.scaled (h : ShortProfile B s w F) :
    (Lane.squared (rescale s F)).Controls (B^2) (2*w) :=
  Lane.square_ctrl (fun _ hx => h.small.bound _ (div_nonneg hx h.pos.le)) h.support

theorem ShortProfile.step_end (h : ShortProfile B s w F) (ht : 0 < t) :
    Ends (quotientStep F t) := by
  intro x hx
  rw [quotientStep,stepDiff,h.ends _ hx,h.ends _ (hx.trans (le_add_of_nonneg_right ht.le)),
    sub_self,zero_div]

theorem ShortProfile.step_support (h : ShortProfile B s w F) (ht : 0 < t) :
    ∀ x, w < x → rescale s (quotientStep F t) x = 0 := by
  intro x hx
  have h₁ : F (x/s) = 0 := h.support _ hx
  have h₂ : F (x/s+t) = 0 := by
    rw [← show (x+t*s)/s = x/s+t by rw [add_div,mul_div_cancel_right₀ _ h.pos.ne']]
    exact h.support _ (hx.trans_le (le_add_of_nonneg_right (mul_nonneg ht.le h.pos.le)))
  rw [rescale,quotientStep,stepDiff,h₁,h₂,sub_self,zero_div]

theorem ShortProfile.step_ctrl (h : ShortProfile B s w F) (ht : 0 < t) :
    (Lane.squared (rescale s (quotientStep F t))).Controls (B^2) (2*w) :=
  Lane.square_ctrl (fun _ hx => (h.small.quotient ht).bound _ (div_nonneg hx h.pos.le))
    (h.step_support ht)

theorem scaled_norm (hw : Window X (pre X)) (hs : Sized X s)
    (he : Ends F) (hf : SmoothCost 4 B F) :
    0 ≤ Test.norm X (Lane.squared (rescale s F)) ∧
    Test.norm X (Lane.squared (rescale s F)) ≤ sqConst B / s := by
  rw [Test.norm,show rescale s F = fun t => F (t/s) from rfl,Lane.squared_scaled]
  exact paired_bounds (k:=0) hw hs.pos hs.le hs.large hs.pre_le he hf

theorem approx_profile (j : ℕ) :
    ∃ B, ShortProfile B 1 (1/2-Four.width j/2) (Four.approximant j) := by
  obtain ⟨B,hB⟩ := Four.approximant_cost j 5
  refine ⟨B,one_pos,fun _ ht => Four.profile_zero (Four.width_pos j) ?_,hB,?_⟩
  · linarith [Four.width_pos j]
  · intro x hx
    rw [rescale,div_one]
    exact Four.profile_zero (Four.width_pos j) hx.le

theorem base_profile : ∃ B, ∀ b : ℝ, 0 < b → ShortProfile B b b baseSieve := by
  obtain ⟨B,hB⟩ := base_cost 5
  exact ⟨B,fun _ hb => ⟨hb,base_ends,hB,fun _ hx => profile_vanish hb hx.le⟩⟩

#print axioms scaled_norm
#print axioms approx_profile
end EHReflect.Arithmetic
