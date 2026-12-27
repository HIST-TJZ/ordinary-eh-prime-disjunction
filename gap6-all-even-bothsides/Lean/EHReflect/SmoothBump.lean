import EHReflect.Terminal
import EHReflect.SmoothHalf

/-! The dyadic profiles are explicit. No assumption about existence of
a smoothing sequence, or about uniform bounds for its derivatives, is needed. -/
noncomputable section
namespace EHReflect.Four
open MeasureTheory Set Filter Real
open scoped ContDiff Topology

theorem small_bound {G : ℝ → ℝ} (hc : Continuous G)
    (l : ∀ x, x < 1/4 → G x = 0) (r : ∀ x, 3/2 < x → G x = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |G x| ≤ M := by
  obtain ⟨M,hM⟩ := continuous_bound_right hc r
  refine ⟨M, (abs_nonneg _).trans (hM 0 le_rfl),?_⟩
  intro x
  rcases le_or_gt 0 x with hx|hx
  · exact hM x hx
  · rw [l x (by linarith),abs_zero]
    exact (abs_nonneg _).trans (hM 0 le_rfl)

theorem gain_bounds : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |gain x| ≤ M ∧
    |deriv gain x| ≤ M ∧ |deriv (deriv gain) x| ≤ M := by
  obtain ⟨_,h₁⟩ := contDiff_infty_iff_deriv.mp gain_smooth
  obtain ⟨_,h₂⟩ := contDiff_infty_iff_deriv.mp h₁
  obtain ⟨A,ha,hA⟩ := small_bound gain_smooth.continuous gain_left gain_right
  obtain ⟨B,_,hB⟩ := small_bound h₁.continuous (zero_deriv_head gain_left) (zero_deriv_tail gain_right)
  obtain ⟨C,_,hC⟩ := small_bound h₂.continuous
    (zero_deriv_head (zero_deriv_head gain_left)) (zero_deriv_tail (zero_deriv_tail gain_right))
  refine ⟨max A (max B C),ha.trans (le_max_left _ _),fun x =>
    ⟨(hA x).trans (le_max_left _ _), (hB x).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hC x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

def slopeBump (η v : ℝ) := -deriv gain (location η v)

theorem loc_deriv (η x : ℝ) : HasDerivAt (location η) (-1/η) x :=
  ((hasDerivAt_id' x).const_sub (1/2:ℝ)).div_const η

theorem slope_deriv (η x : ℝ) :
    HasDerivAt (slopeBump η) (deriv (deriv gain) (location η x) / η) x := by
  have hd := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp gain_smooth).2).1
  convert (((hd (location η x)).hasDerivAt.comp x (loc_deriv η x))).neg using 1
  ring

theorem step_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => approximant (n+1) t - approximant n t) (slopeBump (width n) x) x := by
  have hd := (contDiff_infty_iff_deriv.mp gain_smooth).1
  have he := ((hd (location (width n) x)).hasDerivAt.comp x (loc_deriv (width n) x)).const_mul (width n)
  simp only [approximant_diff,slopeBump]
  convert he using 1
  have := width_pos n
  field_simp
  ring

theorem loc_out {η t : ℝ} (hη : 0 < η) (ht : t ≤ 1/2-2*η ∨ 1/2 ≤ t) :
    location η t < 1/4 ∨ 3/2 < location η t := by
  rcases ht with ht|ht
  · exact .inr ((lt_div_iff₀ hη).mpr (by linarith))
  · exact .inl ((div_lt_iff₀ hη).mpr (by linarith))

theorem step_center {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ x, |gain x| ≤ M ∧ |deriv gain x| ≤ M ∧ |deriv (deriv gain) x| ≤ M)
    (n : ℕ) :
    CenterBump (width n) M (fun t => approximant (n+1) t - approximant n t) (slopeBump (width n)) := by
  have hp := width_pos n
  have hc : Continuous (slopeBump (width n)) :=
    continuous_iff_continuousAt.mpr fun x => (slope_deriv _ x).continuousAt
  have hb : ∀ x, |approximant (n+1) x - approximant n x| ≤ M * width n := by
    intro x
    rw [approximant_diff,abs_mul,abs_of_pos hp,mul_comm]
    exact mul_le_mul_of_nonneg_right (hm _).1 hp.le
  have hf : ProfileTest (fun t => approximant (n+1) t - approximant n t) :=
    ⟨((profile_smooth _).continuous.sub (profile_smooth _).continuous).measurable,
      M*width n,by positivity,fun x _ => hb x⟩
  refine ⟨hp,width_le n,hM,hf,step_deriv n,hc,?_,?_,hb,?_,?_⟩
  · intro x hx
    rw [approximant_diff]
    rcases loc_out hp hx with hx|hx
    · rw [gain_left _ hx,mul_zero]
    · rw [gain_right _ hx,mul_zero]
  · intro x hx
    unfold slopeBump
    rcases loc_out hp hx with hx|hx
    · rw [zero_deriv_head gain_left _ hx,neg_zero]
    · rw [zero_deriv_tail gain_right _ hx,neg_zero]
  · intro x
    rw [slopeBump,abs_neg]
    exact (hm _).2.1
  · intro x h hh
    rcases hh.eq_or_lt with h₀|h₀
    · simp [← h₀]
    obtain ⟨z,_,he⟩ := exists_hasDerivAt_eq_slope (slopeBump (width n))
      (fun y => deriv (deriv gain) (location (width n) y) / width n)
      (show x < x+h by linarith) hc.continuousOn (fun y _ => slope_deriv _ y)
    have hd : |deriv (deriv gain) (location (width n) z) / width n| ≤ M / width n := by
      rw [abs_div,abs_of_pos hp]
      exact div_le_div_of_nonneg_right (hm _).2.2 hp.le
    rw [he,add_sub_cancel_left,abs_div,abs_of_pos h₀,abs_sub_comm] at hd
    exact (div_le_iff₀ h₀).mp hd

theorem concrete_path : TestPath approximant := by
  obtain ⟨M,hM,hm⟩ := gain_bounds
  exact ⟨fun n => approximant_cost n 6, ⟨M,fun n => ⟨_,step_center hM hm n⟩⟩, approximant_limit⟩

theorem half_test_contradiction {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a c : Ω → Parts} {P : ℝ} (hP : 0 ≤ P)
    (ha : Measurable a) (hc : Measurable c) (h₁ : Projection μ a c P) (h₂ : Projection μ c a P)
    (hodd : ∀ᵐ w ∂μ, (a w).sum = 1 ∧ Odd (a w).length ∧
                       (c w).sum = 1 ∧ Odd (c w).length)
    (hmain : ∀ i j, (∫ w, Q (approximant i) (a w) * Q (approximant j) (c w) ∂μ) = 1)
    (hn : ∀ᵐ w ∂μ, ¬ ((a w).length = 1 ∧ (c w).length = 1)) : False :=
  terminal_contradiction concrete_path hP ha hc h₁ h₂ hodd hmain hn

#print axioms concrete_path
#print axioms half_test_contradiction
end EHReflect.Four
