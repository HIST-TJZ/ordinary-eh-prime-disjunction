import EHReflect.BandProjection

/-! Absorb the rank in the one-column projection, using the same
denominator for all three tests of the first list. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set Finset

theorem BudgetBound.mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {a b : ℝ} (h : BudgetBound μ f a) (he : a ≤ b) : BudgetBound μ f b :=
  ⟨h.finite,h.upper.trans he⟩

namespace Four

def adjusted (w : ℕ → ℝ) (f : Parts → ℝ) (l : Parts) :=
  w l.length * f l / denom l.length

theorem adjusted_test {f : Parts → ℝ} {w : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i) {k : ℕ} (hf : STest k f) : STest k (adjusted w f) := by
  have hm := (measurable_of_countable w).comp length_meas
  have hd := (measurable_of_countable denom).comp length_meas
  obtain ⟨B,hB,hf'⟩ := hf.bd
  have h₁ := hw k
  have h₂ := den_pos k
  refine ⟨(hm.mul hf.meas).div hd,w k*B/denom k,by positivity,?_⟩
  intro l hl hb
  rw [adjusted,hl,abs_div,abs_mul,abs_of_nonneg h₁,abs_of_pos h₂]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hf' l hl hb) h₁) h₂.le

theorem adjusted_nonneg {f : Parts → ℝ} {w : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ l, 0 ≤ f l) (l : Parts) : 0 ≤ adjusted w f l :=
  div_nonneg (mul_nonneg (hw _) (hf _)) (den_pos _).le

theorem rank_pay {f : Parts → ℝ} {w : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ k, STest k f) (hp : ∀ l, 0 ≤ f l)
    (m l : ℕ) :
    bandTotal l (low m) (dy m) 1 rankFactor (adjusted w f) ≤
    200 * bandTotal l (low m) (dy m) 1 (fun i => w (i+1)) f := by
  unfold bandTotal rankTotal
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc,← natInt_const_mul,← natInt_const_mul]
  apply natInt_mono (low_pos _) le_rfl
    ((STest.const _ _).mul ((adjusted_test hw (hf _)).indicator (small_meas _)))
    ((STest.const _ _).mul ((hf _).indicator (small_meas _)))
  intro t ht _ _
  by_cases hs : t ∈ small (dy m)
  · rw [indicator_of_mem hs,indicator_of_mem hs,adjusted,ht,denom,rankFactor,Nat.cast_succ]
    have h₁ := mul_nonneg (hw (i+1)) (hp t)
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [h₁]
  · rw [indicator_of_not_mem hs,indicator_of_not_mem hs,mul_zero,mul_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a c : Ω → Parts} {P : ℝ}

theorem Projection.adjust {w : ℕ → ℝ} {f : Parts → ℝ}
    (h : Projection μ a c P) (hP : 0 ≤ P) (p : ℕ × ℕ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ k, STest k f) (hp : ∀ l, 0 ≤ f l) :
    ∃ j, BudgetBound (μ.restrict (blocks a c p)) (fun z => adjusted w f (a z))
      (P/dy p.2 * (200*bandTotal j (low p.1) (dy p.1) 1 (fun i => w (i+1)) f)) := by
  obtain ⟨j,hj⟩ := h p (adjusted w f) (fun _ => adjusted_test hw (hf _))
    (adjusted_nonneg hw hp)
  exact ⟨j,hj.mono (mul_le_mul_of_nonneg_left (rank_pay hw hf hp _ _)
    (div_nonneg hP (dy_pos _).le))⟩

theorem Projection.adjust_full {w : ℕ → ℝ} {f : Parts → ℝ}
    (h : Projection μ a c P) (hP : 0 ≤ P) (p : ℕ × ℕ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ k, STest k f) (hp : ∀ l, 0 ≤ f l) :
    ∃ j, BudgetBound (μ.restrict (blocks a c p)) (fun z => adjusted w f (a z))
      (P/dy p.2 * (200*rankTotal j (low p.1) 1 (fun i => w (i+1)) f)) := by
  obtain ⟨j,hj⟩ := h.adjust hP p hw hf hp
  refine ⟨j,hj.mono ?_⟩
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hP (dy_pos _).le)
  exact mul_le_mul_of_nonneg_left (bandTotal_le (low_pos _) le_rfl (fun i => hw (i+1))
    hf hp _) (by norm_num)

#print axioms Projection.adjust_full
end Four
end EHReflect
