import EHReflect.BandSum
import EHReflect.ReferenceSquare

/-! Uniform gain from the least prime-factor exponent. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set Finset

def bandSq (m : ℕ) (u v s : ℝ) (F : ℝ → ℝ) : ℝ :=
  bandTotal m u v s (fun _ => 1) (rankSq F)

theorem bandSq_le {u v s : ℝ} (hu : 0 < u) (hs : s ≤ 1) {F : ℝ → ℝ}
    (hF : ProfileTest F) (m : ℕ) : bandSq m u v s F ≤ refSq m u s F := by
  unfold bandSq bandTotal rankTotal refSq
  apply sum_le_sum
  intro i hi
  rw [one_mul]
  have ht := rankSq_test hF (i+1)
  apply natInt_mono hu hs (ht.indicator (small_meas v)) ht
  intro l _ _ _
  by_cases h : l ∈ small v
  · rw [indicator_of_mem h]
  · rw [indicator_of_not_mem h]
    exact sq_nonneg _

theorem bandSq_gain {u v s C : ℝ} (hu : 0 < u) (h₁ : u ≤ v) (h₂ : v < s) (hs : s ≤ 1)
    {F g : ℝ → ℝ} (hF : ProfileTest F) (hd : ∀ x, HasDerivAt F (g x) x) (hg : Continuous g)
    (hC : 0 ≤ C) (he : ∀ h ∈ Ioc u v, energy (s-h) (stepDiff g h) ≤ C*h^2)
    (m : ℕ) : bandSq m u v s F ≤ C*v^2 := by
  have hv := hu.trans_le h₁
  cases m with
  | zero =>
    simp only [bandSq,bandTotal,rankTotal,range_zero,sum_empty]
    positivity
  | succ m =>
    rw [show C*v^2=v*(C*v) by ring]
    apply band_bound hu h₁ h₂ hs (rankSq_test hF) (fun _ => sq_nonneg _) (Q_pow_symm _ _)
      (fun _ => zero_le_one) m (by positivity)
    intro x hx
    have hx' := hu.trans hx.1
    have hx'' := hx.2.trans_lt h₂
    have h' := refSq_bound hu (sub_pos.mpr hx'') (by linarith : s-x ≤ 1)
      (hF.step hx'.le) (stepDiff_deriv hd x) (stepDiff_continuous hg x) m
    have hstep : (fun l => rankSq F (x::l)) = rankSq (stepDiff F x) := by
      funext l
      rw [rankSq,Q_step,rankSq]
    rw [hstep]
    simp only [rankTotal,one_mul]
    refine (h'.trans (he x hx)).trans ?_
    have hp := mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ C*x by positivity)
    linarith only [hp]

theorem interval_energy_bound {s a b M : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ s)
    {g : ℝ → ℝ} (hg : Continuous g) (hM : 0 ≤ M)
    (hzero : ∀ x, x ≤ a ∨ b ≤ x → g x = 0)
    (hbound : ∀ x, |g x| ≤ M) :
    energy s g ≤ (b-a)*M^2 := by
  have hi (x y : ℝ) := (hg.pow 2).intervalIntegrable (μ:=volume) x y
  have h₁ : (∫ x in (0:ℝ)..a, g x ^ 2) = 0 := by
    rw [intervalIntegral.integral_of_le ha]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [hzero x (.inl hx.2)]
    simp
  have h₂ : (∫ x in b..s, g x ^ 2) = 0 := by
    rw [intervalIntegral.integral_of_le hb]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [hzero x (.inr hx.1.le)]
    simp
  unfold energy
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a s),h₁,zero_add,
    ← intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b s),h₂,add_zero]
  have he : (∫ _ in a..b, M^2) = (b-a)*M^2 := by rw [intervalIntegral.integral_const,smul_eq_mul]
  rw [← he]
  apply intervalIntegral.integral_mono_on hab (hi a b) (continuous_const.intervalIntegrable _ _)
  intro x _
  exact sq_le_sq.mpr (by rw [abs_of_nonneg hM]; exact hbound x)

structure CenterBump (η M : ℝ) (F g : ℝ → ℝ) : Prop where
  width : 0 < η
  narrow : η ≤ 1/16
  nonneg : 0 ≤ M
  profile : ProfileTest F
  deriv : ∀ x, HasDerivAt F (g x) x
  cont : Continuous g
  out : ∀ t, t ≤ 1/2-2*η ∨ 1/2 ≤ t → F t = 0
  dout : ∀ t, t ≤ 1/2-2*η ∨ 1/2 ≤ t → g t = 0
  bound : ∀ t, |F t| ≤ M*η
  dbound : ∀ t, |g t| ≤ M
  lip : ∀ t h, 0 ≤ h → |g t-g (t+h)| ≤ (M/η)*h

variable {η M : ℝ} {F g : ℝ → ℝ}

theorem CenterBump.energy_le (h : CenterBump η M F g) :
    energy 1 g ≤ 2*η*M^2 := by
  have hb := h.narrow
  have hp := h.width
  have he := interval_energy_bound (a:=1/2-2*η) (b:=1/2) (s:=1) (by linarith)
    (by linarith) (by linarith) h.cont h.nonneg h.dout h.dbound
  exact he.trans_eq (by ring)

theorem CenterBump.step_energy (h : CenterBump η M F g) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ η) :
    energy (1-x) (stepDiff g x) ≤ (3*M^2/η)*x^2 := by
  have hb := h.narrow
  have hp := h.width
  have hm := h.nonneg
  have hz : ∀ t, t ≤ 1/2-2*η-x ∨ 1/2 ≤ t → stepDiff g x t = 0 := by
    intro t ht
    unfold stepDiff
    rcases ht with ht|ht
    · rw [h.dout _ (.inl (by linarith)),h.dout _ (.inl (by linarith)),sub_zero]
    · rw [h.dout _ (.inr ht),h.dout _ (.inr (by linarith)),sub_zero]
  have he := interval_energy_bound (a:=1/2-2*η-x) (b:=1/2) (s:=1-x) (by linarith)
    (by linarith) (by linarith) (stepDiff_continuous h.cont x) (show 0 ≤ M/η*x by positivity)
    hz (fun t => h.lip t x hx)
  refine he.trans ?_
  calc
    _ ≤ 3*η * (M/η*x)^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = _ := by field_simp; ring

theorem CenterBump.small_square (h : CenterBump η M F g) {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ η) (m : ℕ) :
    bandSq m u v 1 F ≤ (3*M^2/η)*v^2 := by
  have hp := h.width
  exact bandSq_gain hu huv (by linarith [h.narrow]) le_rfl h.profile h.deriv h.cont (by positivity)
    (fun _ hx => h.step_energy (hu.trans hx.1).le (hx.2.trans hv)) m

theorem CenterBump.all_square (h : CenterBump η M F g) {u v : ℝ} (hu : 0 < u) (m : ℕ) :
    bandSq m u v 1 F ≤ 2*η*M^2 :=
  (bandSq_le hu le_rfl h.profile m).trans
    ((refSq_bound hu zero_lt_one le_rfl h.profile h.deriv h.cont m).trans h.energy_le)

#print axioms CenterBump.small_square
#print axioms CenterBump.all_square
end EHReflect
