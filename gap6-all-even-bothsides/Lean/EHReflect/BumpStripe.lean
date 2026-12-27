import EHReflect.ShiftStripe
import EHReflect.BumpSquare

noncomputable section
namespace EHReflect
open MeasureTheory Set

def overId (F : ℝ → ℝ) (x : ℝ) := F x / x
def reverseProfile (F : ℝ → ℝ) (x : ℝ) := F (1-x)

theorem times_over {F : ℝ → ℝ} (h : F 0 = 0) : timesId (overId F) = F := by
  funext x
  unfold timesId overId
  by_cases hx : x = 0
  · simp [hx,h]
  · field_simp

theorem integral_abs_window {F : ℝ → ℝ} {B a b : ℝ} (hB : 0 ≤ B) (hab : a ≤ b)
    (hf : ∀ x, |F x| ≤ B) (hzero : ∀ x, x ≤ a ∨ b ≤ x → F x = 0) (z : ℝ) :
    (∫ x, |F (x+z)| ∂unitMeasure) ≤ B*(b-a) := by
  have hz : ∀ x, x ∉ Icc (a-z) (b-z) → |F (x+z)| = 0 := by
    intro x hx
    rw [hzero,abs_zero]
    simp only [mem_Icc,not_and_or] at hx
    rcases hx with hx|hx
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hvol : (unitMeasure.restrict (Icc (a-z) (b-z))).real univ ≤ b-a := by
    unfold unitMeasure
    rw [Measure.restrict_restrict measurableSet_Icc,measureReal_def,Measure.restrict_apply_univ]
    have ht := measureReal_mono (μ:=volume)
      (inter_subset_left (s:=Icc (a-z) (b-z)) (t:=Ioo 0 1))
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    rw [Real.volume_real_Icc_of_le (by linarith)] at ht
    apply ht.trans
    linarith
  have hb : ∀ᵐ x ∂unitMeasure.restrict (Icc (a-z) (b-z)), ‖|F (x+z)|‖ ≤ B :=
    Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs,abs_abs]; exact hf _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact
    (norm_integral_le_of_norm_le_const hb).trans (mul_le_mul_of_nonneg_left hvol hB))

theorem stripe_of_support {F : ℝ → ℝ} {B a b : ℝ} (hB : 0 ≤ B)
    (ha : 1/4 ≤ a) (hab : a ≤ b)
    (hm : Measurable F) (hf : ∀ x, |F x| ≤ B)
    (hzero : ∀ x, x ≤ a ∨ b ≤ x → F x = 0) :
    Stripe (overId F) (4*B*(b-a)) := by
  have h₀ := hzero 0 (Or.inl (by linarith))
  have ho : ∀ x, x ≤ a ∨ b ≤ x → overId F x = 0 := by
    intro x hx
    rw [overId,hzero _ hx,zero_div]
  have hb : ∀ x, |overId F x| ≤ 4*B := by
    intro x
    rcases le_total x a with hx|hx
    · rw [ho _ (.inl hx),abs_zero]
      positivity
    have hx' : 0 < x := by linarith
    rw [overId,abs_div,abs_of_pos hx',div_le_iff₀ hx']
    nlinarith [hf x]
  have hg : ProfileTest (overId F) :=
    ⟨hm.div measurable_id,4*B,by positivity,fun x _ => hb x⟩
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hab),hg,?_,?_⟩
  · rw [times_over h₀]
    exact ⟨hm,B,hB,fun x _ => hf x⟩
  · intro z _
    exact integral_abs_window (by positivity) hab hb ho z

variable {η M : ℝ} {F g : ℝ → ℝ}

theorem CenterBump.stripe (h : CenterBump η M F g) : Stripe (overId F) (8*M*η^2) := by
  have hp := h.width
  have hm := h.nonneg
  have hs := stripe_of_support (by positivity : 0 ≤ M*η)
    (by linarith [h.narrow] : 1/4 ≤ 1/2-2*η) (by linarith : 1/2-2*η ≤ 1/2)
    h.profile.meas h.bound h.out
  convert hs using 1
  ring

theorem CenterBump.reverse_stripe (h : CenterBump η M F g) :
    Stripe (overId (reverseProfile F)) (8*M*η^2) := by
  have hp := h.width
  have hm := h.nonneg
  have hmeas : Measurable (reverseProfile F) :=
    h.profile.meas.comp (measurable_const.sub measurable_id)
  have hz : ∀ x, x ≤ 1/2 ∨ 1/2+2*η ≤ x → reverseProfile F x = 0 := by
    intro x hx
    exact h.out _ (by rcases hx with hx|hx; exact Or.inr (by linarith); exact Or.inl (by linarith))
  have hs := stripe_of_support (by positivity : 0 ≤ M*η) (by norm_num : (1:ℝ)/4 ≤ 1/2)
    (by linarith : 1/2 ≤ 1/2+2*η) hmeas (fun x => h.bound (1-x)) hz
  convert hs using 1
  ring

#print axioms CenterBump.stripe
#print axioms CenterBump.reverse_stripe
end EHReflect
