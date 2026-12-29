import EHReflect.PowerDomain224

noncomputable section
namespace EHReflect.Arithmetic.WidePower224
open Short Limit Filter Topology Moments MeasureTheory Finset
open scoped ContDiff

structure Clip (L : ℝ) (χ : ℝ→ℝ) : Prop where
  positive : 0<L
  wide : 1<L
  smooth : ContDiff ℝ ∞ χ
  one : ∀ x,x≤1 → χ x=1
  zero : ∀ x,L≤x → χ x=0

def reverse (j : ℕ) (L : ℝ) (χ : ℝ→ℝ) (u : ℝ) := (L*u)^j*χ (L*u)
def short (j : ℕ) (h y : ℝ) (χ : ℝ→ℝ) := shortPart j y h χ

theorem reverse_smooth {L : ℝ} {χ : ℝ→ℝ} (c : Clip L χ) (j : ℕ) :
    ContDiff ℝ ∞ (reverse j L χ) :=
  ((contDiff_const.mul contDiff_id).pow j).mul (c.smooth.comp (contDiff_const.mul contDiff_id))

theorem reverse_ends {L : ℝ} {χ : ℝ→ℝ} (c : Clip L χ) (j : ℕ) :
    Ends (reverse j L χ) := by
  intro x hx
  rw [reverse,c.zero _ (by nlinarith only [mul_le_mul_of_nonneg_left hx c.positive.le]),mul_zero]

theorem short_smooth {L : ℝ} {χ : ℝ→ℝ} (c : Clip L χ) (j : ℕ) (h y : ℝ) :
    ContDiff ℝ ∞ (short j h y χ) :=
  ((contDiff_const.sub contDiff_id).pow j).mul
    (contDiff_const.sub (c.smooth.comp ((contDiff_const.sub contDiff_id).div_const _)))

theorem short_zero {L : ℝ} {χ : ℝ→ℝ} (c : Clip L χ) (j : ℕ) {h y x : ℝ}
    (hh : 0<h) (hx : y-h≤x) : short j h y χ x=0 := by
  rw [short,shortPart,c.one _ ((div_le_one hh).mpr (by linarith)),sub_self,mul_zero]

theorem short_ends {L : ℝ} {χ : ℝ→ℝ} (c : Clip L χ) (j : ℕ) {h y : ℝ} (hh : 0<h) (hy : y≤1) :
    Ends (short j h y χ) := fun x hx=>short_zero c j hh (by linarith)

theorem short_cost {L : ℝ} {χ : ℝ→ℝ} (c : Clip L χ) (j : ℕ) {h : ℝ} (hh : 0<h) :
    ∃ B,∀ y,y≤1 → SmoothCost 6 B (short j h y χ) := by
  obtain ⟨B,hB⟩ := Four.smooth_cost (b:=1) (short_smooth c j h 1)
    (fun x hx=>short_zero c j hh (by linarith)) 6
  refine ⟨B,fun y hy=>?_⟩
  have he : short j h y χ=slide (short j h 1 χ) (1-y) := by
    funext x
    simp only [slide,short,shortPart,show 1-(x+(1-y))=y-x by ring]
  rw [he]
  exact slide_cost hB (sub_nonneg.mpr hy)

theorem slope_deriv {L : ℝ} {χ : ℝ→ℝ} (c : Clip L χ) (j : ℕ) {h y : ℝ}
    (hh : 0<h) (hy : L*h<y) :
    deriv (short j h y χ) 0 = -powerSlope j y := by
  have hd : HasDerivAt (complete j y) (-powerSlope j y) 0 := by
    simpa only [complete,powerSlope,sub_zero,mul_neg_one] using
      (((hasDerivAt_id' (0:ℝ)).const_sub y).pow j)
  apply HasDerivAt.deriv (hd.congr_of_eventuallyEq ?_)
  have ht : 0<y-L*h := by linarith
  filter_upwards [gt_mem_nhds ht] with x hx
  have h₁ : L≤(y-x)/h := (le_div_iff₀ hh).mpr (by linarith)
  simp only [short,shortPart,complete,c.zero _ h₁,sub_zero,mul_one]

theorem shifted_completion {L : ℝ} {χ : ℝ→ℝ} (c : Clip L χ)
    (l : Parts) (j : ℕ) (y : ℝ) {h : ℝ} (hh : 0<h) :
    Q (complete j y) l-Q (short j h y χ) l =
      (-1:ℝ)^l.length*(h^j*Q (rescale (L*h) (slide (reverse j L χ) ((y-l.sum)/(L*h)))) l) := by
  let F := rescale (L*h) (slide (reverse j L χ) ((y-l.sum)/(L*h)))
  have he : (fun v=>complete j y v-short j h y χ v) = fun v=>h^j*F (l.sum-v) := by
    funext v
    have hp : L*((l.sum-v)/(L*h)+(y-l.sum)/(L*h))=(y-v)/h := by
      field_simp [c.positive.ne',hh.ne']
      <;> ring
    simp only [short,shortPart,complete,F,rescale,slide,reverse,hp]
    rw [div_pow,← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero j hh.ne')]
    ring
  have hd := diff_sub l (complete j y) (short j h y χ) 0
  rw [he,diff_mul] at hd
  change h^j*Q (fun v=>F (l.sum-v)) l=Q (complete j y) l-Q (short j h y χ) l at hd
  rw [Q_reflect] at hd
  exact hd.symm.trans (mul_left_comm _ _ _)

theorem shifted_abs {L : ℝ} {χ : ℝ→ℝ} (c : Clip L χ)
    (X j : ℕ) {T : ℕ} (ht : Squarefree T) (y : ℝ) {h : ℝ} (hh : 0<h) :
    |sieve (Real.log X) (complete j y) T-sieve (Real.log X) (short j h y χ) T|=
      h^j*|weightAt X (L*h) (slide (reverse j L χ) ((y-part (Real.log X) T)/(L*h))) T| := by
  rw [sieve,sieve,shifted_completion c _ _ _ hh,parts_sum _ ht,abs_mul,abs_pow,abs_neg,
    abs_one,one_pow,one_mul,abs_mul,abs_of_nonneg (pow_nonneg hh.le _)]
  rfl

#print axioms shifted_abs
#print axioms slope_deriv
end EHReflect.Arithmetic.WidePower224
