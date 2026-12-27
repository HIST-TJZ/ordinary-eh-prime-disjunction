import EHReflect.CubeBasic
import EHReflect.ProfileTest

/-! The first-moment argument uses |Q(v G(v))|. Multiplying by v
allows us to pay for one selected part exactly. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set

def translate (G : ℝ → ℝ) (h x : ℝ) := G (x+h)
def timesId (G : ℝ → ℝ) (x : ℝ) := x * G x
def absQ (G : ℝ → ℝ) (l : Parts) := |Q G l|

theorem STest.abs {k : ℕ} {f : Parts → ℝ} (hf : STest k f) :
    STest k (fun l => |f l|) := by
  obtain ⟨B,hB,h⟩ := hf.bd
  exact ⟨continuous_abs.measurable.comp hf.meas,B,hB,fun l hl hb => (abs_abs _).trans_le (h l hl hb)⟩

theorem ProfileTest.absQ_test {G : ℝ → ℝ} (hg : ProfileTest G) (k : ℕ) :
    STest k (absQ G) := (hg.Qtest k).abs

theorem ProfileTest.translate {G : ℝ → ℝ} (hg : ProfileTest G) {h : ℝ} (hh : 0 ≤ h) :
    ProfileTest (translate G h) := by
  obtain ⟨B,hB,hg'⟩ := hg.bd
  exact ⟨hg.meas.comp (measurable_id.add measurable_const),B,hB,
    fun x hx => hg' _ (add_nonneg hx hh)⟩

theorem Q_translate (G : ℝ → ℝ) (h : ℝ) (l : Parts) :
    Q (translate G h) l = diff l G h := by
  unfold Q translate
  rw [diff_shift,zero_add]

theorem diff_timesId (G : ℝ → ℝ) (h : ℝ) (l : Parts) :
    Q (timesId G) (h::l) = Q (timesId G) l - Q (timesId (translate G h)) l -
      h * diff l G h := by
  have he : translate (timesId G) h = fun x => timesId (translate G h) x + h * translate G h x := by
    funext x
    unfold timesId translate
    ring
  rw [Q,diff_cons,zero_add,← Q_translate _ h,he]
  unfold Q
  rw [diff_add,diff_mul,show diff l (translate G h) 0 = diff l G h from Q_translate _ _ _]
  ring

theorem absQ_timesId (G : ℝ → ℝ) {h : ℝ} (hh : 0 ≤ h) (l : Parts) :
    absQ (timesId G) (h::l) ≤
      absQ (timesId G) l + absQ (timesId (translate G h)) l + h * |diff l G h| := by
  unfold absQ
  rw [diff_timesId]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hh]
  exact add_le_add (abs_sub _ _) le_rfl

structure Stripe (G : ℝ → ℝ) (D : ℝ) : Prop where
  nn : 0 ≤ D
  profile : ProfileTest G
  scaled : ProfileTest (timesId G)
  window : ∀ z, 0 ≤ z → (∫ x, |G (x+z)| ∂unitMeasure) ≤ D

theorem Stripe.shift {G : ℝ → ℝ} {D : ℝ} (hg : Stripe G D) {h : ℝ} (hh : 0 ≤ h) :
    Stripe (translate G h) D := by
  refine ⟨hg.nn,hg.profile.translate hh,?_,?_⟩
  · obtain ⟨B,hB,hg'⟩ := hg.scaled.bd
    refine ⟨measurable_id.mul (hg.profile.translate hh).meas,B,hB,?_⟩
    intro x hx
    apply le_trans _ (hg' (x+h) (add_nonneg hx hh))
    unfold timesId translate
    rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg (add_nonneg hx hh)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · intro z hz
    simp only [translate,add_assoc]
    exact hg.window _ (add_nonneg hz hh)

theorem ProfileTest.diff_integrable {G : ℝ → ℝ} (hg : ProfileTest G) {l : Parts} (hl : inBox l)
    {z : ℝ} (hz : 0 ≤ z) : Integrable (fun x => |diff l G (x+z)|) unitMeasure := by
  obtain ⟨B,hB,h⟩ := hg.bd
  have hm := mdiff (measurable_const (a:=l)) hg.meas (measurable_id.add_const z)
  apply OneTest.integrable
  refine ⟨continuous_abs.measurable.comp hm,2^l.length*B,by positivity,?_⟩
  intro t ht
  rw [abs_abs]
  exact diff_box_bound h hl (add_nonneg ht.1 hz)

theorem Stripe.diff_L1 {G : ℝ → ℝ} {D : ℝ} (hg : Stripe G D) {l : Parts} (hl : inBox l)
    {z : ℝ} (hz : 0 ≤ z) :
    (∫ x, |diff l G (x+z)| ∂unitMeasure) ≤ 2^l.length * D := by
  induction l generalizing z with
  | nil => simpa using hg.window z hz
  | cons a l ih =>
    have h := List.forall_mem_cons.mp hl
    have h₁ := hg.profile.diff_integrable hl hz
    have h₂ := hg.profile.diff_integrable h.2 hz
    have h₃ := hg.profile.diff_integrable h.2 (add_nonneg hz h.1.1)
    rw [List.length_cons,pow_succ']
    apply (integral_mono h₁ (h₂.add h₃) _).trans
    · simp only [Pi.add_apply]
      rw [integral_add h₂ h₃]
      linarith only [ih h.2 hz,ih h.2 (add_nonneg hz h.1.1)]
    · intro x
      simp only [diff_cons,Pi.add_apply,add_assoc]
      exact abs_sub _ _

#print axioms Stripe.diff_L1
end EHReflect
