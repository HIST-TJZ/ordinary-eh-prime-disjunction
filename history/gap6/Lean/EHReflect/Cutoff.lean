import EHReflect.TruncatedMass

/-! Differences between two truncation levels. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set Finset

theorem density_exclude {v : ℝ} {l : Parts} (h : l ∈ small v) :
    density v l = 0 := by
  induction l with
  | nil => simp [small] at h
  | cons x l ih =>
    have he : x ≤ v ∨ l ∈ small v := by simpa [small,List.exists_mem_cons] using h
    rw [density_cons]
    rcases he with h₁|h₂
    · rw [densityAtom,sieveGate,if_neg (not_lt.mpr h₁),zero_mul]
    · rw [ih h₂,mul_zero]

theorem density_no_small {u v : ℝ} (huv : u ≤ v) {l : Parts} (h : l ∉ small v) :
    density u l = density v l := by
  induction l with
  | nil => simp [density]
  | cons x l ih =>
    have he : v < x ∧ l ∉ small v := by simpa [small,List.exists_mem_cons] using h
    rw [density_cons,density_cons,ih he.2,densityAtom,densityAtom,sieveGate,sieveGate,
      if_pos he.1,if_pos (huv.trans_lt he.1)]

theorem natInt_cut {u v s : ℝ} (hu : 0 < u) (huv : u ≤ v) (hs : s ≤ 1)
    {n : ℕ} {f : Parts → ℝ} (hf : STest (n+1) f) :
    natInt n u s f = natInt n v s f + natInt n u s ((small v).indicator f) := by
  have ht := ((density_test (hu.trans_le huv) _).mul hf).integrable hs
  have hw := ((density_test hu _).mul (hf.indicator (small_meas v))).integrable hs
  unfold natInt
  rw [← add_div,← integral_add ht hw]
  congr 1
  apply integral_congr_ae
  filter_upwards with l
  by_cases h : l ∈ small v
  · rw [indicator_of_mem h,density_exclude h,zero_mul,zero_add]
  · rw [indicator_of_not_mem h,mul_zero,add_zero,density_no_small huv h]

theorem rankTotal_cut {u v s : ℝ} (hu : 0 < u) (huv : u ≤ v) (hs : s ≤ 1)
    {f : Parts → ℝ} (hf : ∀ k, STest k f) (m : ℕ) (w : ℕ → ℝ) :
    rankTotal m u s w f = rankTotal m v s w f + bandTotal m u v s w f := by
  unfold bandTotal rankTotal
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [natInt_cut hu huv hs (hf (i+1)),mul_add]

theorem rankTotal_scale (m : ℕ) (u s a c : ℝ) (w : ℕ → ℝ) (f : Parts → ℝ) :
    rankTotal m u s (fun i => a*w i) (fun l => c*f l) = a*c*rankTotal m u s w f := by
  unfold rankTotal
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro _ _
  rw [natInt_const_mul]
  ring

theorem rankTotal_mono {u s : ℝ} (hu : 0 < u) (hs : s ≤ 1)
    {w z : ℕ → ℝ} {f g : Parts → ℝ} (hf : ∀ k, STest k f) (hg : ∀ k, STest k g)
    (he : ∀ l : Parts, posList l → l.sum = s →
      w (l.length-1) * f l ≤ z (l.length-1) * g l) (m : ℕ) :
    rankTotal m u s w f ≤ rankTotal m u s z g := by
  unfold rankTotal
  apply sum_le_sum
  intro i hi
  rw [← natInt_const_mul,← natInt_const_mul]
  apply natInt_mono hu hs ((STest.const _ _).mul (hf _)) ((STest.const _ _).mul (hg _))
  intro l hl hp hsum
  simpa [hl] using he l hp hsum

theorem bandTotal_le {u v s : ℝ} (hu : 0 < u) (hs : s ≤ 1)
    {w : ℕ → ℝ} {f : Parts → ℝ} (hw : ∀ i, 0 ≤ w i) (hf : ∀ k, STest k f)
    (hp : ∀ l, 0 ≤ f l) (m : ℕ) : bandTotal m u v s w f ≤ rankTotal m u s w f := by
  apply rankTotal_mono hu hs (fun _ => (hf _).indicator (small_meas v)) hf
  intro l _ _
  apply mul_le_mul_of_nonneg_left _ (hw _)
  by_cases h : l ∈ small v
  · rw [indicator_of_mem h]
  · rw [indicator_of_not_mem h]
    exact hp _

#print axioms rankTotal_cut
end EHReflect
