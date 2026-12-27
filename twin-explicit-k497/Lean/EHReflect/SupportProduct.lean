import EHReflect.MarkConclusion

/-! Truncate the product, not each of the three factors separately. Bound the discarded integral by the harmonic density. -/
noncomputable section
namespace EHReflect.Resolution.Support
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Moments

def clip (t : ℝ) (l : Parts) := max 0 (min 1 ((l.prod-t)/t))
def faceCost (B t : ℝ) := B*(3*t) + (B*(2*t))*(3*Real.log (1/t)^2)

variable {l : Parts} {t B x : ℝ} {g : Parts → ℝ}

theorem clip_cont (t : ℝ) : Continuous (clip t) :=
  continuous_const.max (continuous_const.min ((List.continuous_prod.sub continuous_const).div_const _))

theorem clip_nn (t : ℝ) (l : Parts) : 0 ≤ clip t l := le_max_left _ _
theorem clip_le (t : ℝ) (l : Parts) : clip t l ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem clip_zero (ht : 0 < t) (h : l.prod ≤ t) : clip t l = 0 := by
  unfold clip
  exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) ht.le))

theorem clip_one (ht : 0 < t) (h : 2*t ≤ l.prod) : clip t l = 1 := by
  unfold clip
  rw [min_eq_left ((le_div_iff₀ ht).mpr (by linarith)),max_eq_right zero_le_one]

theorem clip_div (ht : 0 < t) (hl : posList l) : clip t l ≤ (1/t)*l.prod := by
  rcases le_total l.prod t with hs|hs
  · rw [clip_zero ht hs]
    exact mul_nonneg (by positivity) (pos_product hl).le
  rw [one_div,inv_mul_eq_div]
  exact (clip_le _ _).trans ((one_le_div ht).mpr hs)

theorem piecewise (ht : 0 < t) (ht' : t < 1) (hl : posList l) (hx : 0 ≤ x) (hb : x ≤ B) :
    x ≤ B*wordSum (below t) l + B*(2*t)*density t l + x*clip t l := by
  have hB := hx.trans hb
  have hw := wordSum_below t l
  have ha := mul_nonneg hB hw.1
  have hd := mul_nonneg (show 0 ≤ B*(2*t) by positivity) (density_nonneg ht l)
  have hv := mul_nonneg hx (clip_nn t l)
  rcases le_total (2*t) l.prod with h|h
  · rw [clip_one ht h,mul_one]
    exact le_add_of_nonneg_left (add_nonneg ha hd)
  apply le_add_of_le_of_nonneg _ hv
  by_cases h₀ : l ∈ small t
  · exact (hb.trans (le_mul_of_one_le_right hB (hw.2 h₀))).trans (le_add_of_nonneg_right hd)
  have hh : t < least l := (least_gt ht').mpr fun y hy =>
    lt_of_not_ge fun h' => h₀ ⟨y,hy,h'⟩
  apply le_add_of_nonneg_of_le ha
  rw [density_reciprocal hh,mul_one_div]
  exact hb.trans ((le_div_iff₀ (pos_product hl)).mpr (mul_le_mul_of_nonneg_left h hB))

theorem density_int (ht : 0 < t) (ht' : t ≤ 1) :
    (∫ l, density t l ∂simplex 2 1) ≤ 3*Real.log (1/t)^2 := by
  have h := mass_rank_bound ht ht' zero_le_one (le_refl 1) 2
  norm_num [natInt,Nat.factorial] at h ⊢
  linarith only [h]

theorem truncate (hg : AllTests g) (hu : ∀ l, 0 ≤ g l ∧ g l ≤ B)
    (ht : 0 < t) (ht' : t < 1) :
    (∫ l, g l ∂simplex 2 1) ≤ faceCost B t + ∫ l, g l * clip t l ∂simplex 2 1 := by
  have hi := (((below_test t).sum (2+1)).integrable (s:=1) le_rfl).const_mul B
  have hj := ((density_test ht (2+1)).integrable (s:=1) le_rfl).const_mul (B*(2*t))
  have hk := ((hg (2+1)).mul (continuous_STest (clip_cont t) _)).integrable (s:=1) le_rfl
  have hb := (hu []).1.trans (hu []).2
  have hm : g ≤ᵐ[simplex 2 1] fun l =>
      B*wordSum (below t) l+B*(2*t)*density t l+g l*clip t l := by
    filter_upwards [simplex_ae 2 1] with l hl
    exact piecewise ht ht' hl.2.1 (hu l).1 (hu l).2
  refine (integral_mono_ae ((hg (2+1)).integrable le_rfl) ((hi.add hj).add hk) hm).trans ?_
  simp only [Pi.add_apply]
  have hi' := integral_add (hi.add hj) hk
  simp only [Pi.add_apply] at hi'
  rw [hi',integral_add hi hj,integral_const_mul,integral_const_mul]
  exact add_le_add_right (add_le_add (mul_le_mul_of_nonneg_left (words_thin ht ht'.le) hb)
    (mul_le_mul_of_nonneg_left (density_int ht ht'.le) (by positivity))) _

#print axioms clip_div
#print axioms piecewise
#print axioms density_int
#print axioms truncate

end EHReflect.Resolution.Support
