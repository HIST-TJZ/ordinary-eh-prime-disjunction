import EHReflect.EvenSign224

noncomputable section
namespace EHReflect.Resolution.EvenSlope224
open Set MeasureTheory Filter Topology Short Limit Arithmetic
open scoped ContDiff NNReal
open Base224 (raw_zero raw_inner raw_even raw_bounds ε ε_pos)
open BaseBump224 (κ κ_nn κ_int κ_mass)
open Even224 (conv profile conv_formula conv_int conv0_lower conv0_pos)

def P (x : ℝ) := (1-x^2)^3

def C : ℝ≥0 := 859/500

theorem P_deriv (x : ℝ) : HasDerivAt P (-6*x*(1-x^2)^2) x := by
  unfold P
  convert ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2)).pow 3 using 1 <;> simp <;> ring

theorem P_slope {x : ℝ} (hx : 0≤x) (hx' : x≤1) : |deriv P x|≤C := by
  rw [(P_deriv x).deriv]
  have ha : 0≤x^2 ∧ x^2≤1 := ⟨sq_nonneg _,by nlinarith only [mul_nonneg (sub_nonneg.mpr hx') (add_nonneg hx zero_le_one)]⟩
  have hh : 0≤16+40*(1-x^2)+75*(1-x^2)^2+125*(1-x^2)^3 := by
    have := sub_nonneg.mpr ha.2
    positivity
  have h := mul_nonneg (sq_nonneg (5*x^2-1)) hh
  have h₁ : x^2*(1-x^2)^4≤256/3125 := by nlinarith only [h]
  have h₂ : (-6*x*(1-x^2)^2)^2≤(859/500:ℝ)^2 := by nlinarith only [h₁]
  change |(-6*x*(1-x^2)^2)|≤(859/500:ℝ)
  rw [← sq_abs] at h₂
  nlinarith only [h₂,abs_nonneg (-6*x*(1-x^2)^2),sq_nonneg (|(-6*x*(1-x^2)^2)|-859/500)]

theorem P_lip : LipschitzOnWith C P (Icc 0 1) := by
  apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_deriv_le
  · intro x _
    exact (P_deriv x).differentiableAt
  · intro x hx
    exact P_slope hx.1 hx.2

def clip (x : ℝ) := min 1 |x|

theorem clip_mem (x : ℝ) : clip x∈Icc 0 1 := ⟨le_min zero_le_one (abs_nonneg _),min_le_left _ _⟩

theorem clip_lip (x y : ℝ) : |clip x-clip y|≤|x-y| := by
  unfold clip
  have ha := abs_sub_abs_le_abs_sub x y
  have hb := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm y x] at hb
  by_cases hx : |x|≤1 <;> by_cases hy : |y|≤1
  · rw [min_eq_right hx,min_eq_right hy]
    exact abs_le.mpr ⟨by linarith,ha⟩
  · rw [min_eq_right hx,min_eq_left (le_of_not_ge hy)]
    exact abs_le.mpr ⟨by linarith only [hb,lt_of_not_ge hy],by linarith [abs_nonneg (x-y)]⟩
  · rw [min_eq_left (le_of_not_ge hx),min_eq_right hy]
    exact abs_le.mpr ⟨by linarith [abs_nonneg (x-y)],by linarith only [ha,lt_of_not_ge hx]⟩
  · rw [min_eq_left (le_of_not_ge hx),min_eq_left (le_of_not_ge hy),sub_self,abs_zero]
    exact abs_nonneg _

theorem raw_clip (x : ℝ) : Base224.raw x=P (clip x) := by
  by_cases h : 1≤|x|
  · rw [raw_zero h,clip,min_eq_left h]
    norm_num [P]
  · have hh := lt_of_not_ge h
    rw [raw_inner hh,clip,min_eq_right hh.le,P,sq_abs]

theorem raw_lip (x y : ℝ) : |Base224.raw x-Base224.raw y|≤(C:ℝ)*|x-y| := by
  rw [raw_clip,raw_clip]
  have h := P_lip.dist_le_mul (x:=clip x) (clip_mem x) (y:=clip y) (clip_mem y)
  rw [Real.dist_eq,Real.dist_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_left (clip_lip x y) C.coe_nonneg)

theorem conv_lip : LipschitzWith C conv := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,conv_formula,conv_formula,← integral_sub (conv_int x) (conv_int y)]
  apply (abs_integral_le_integral_abs).trans
  have h : ∫ t, κ t*((C:ℝ)*|x-y|) = (C:ℝ)*|x-y| := by rw [integral_mul_const,κ_mass,one_mul]
  rw [Real.dist_eq,← h]
  apply integral_mono ((conv_int x).sub (conv_int y)).abs (κ_int.mul_const _)
  intro t
  change |κ t*Base224.raw (x-t)-κ t*Base224.raw (y-t)|≤κ t*((C:ℝ)*|x-y|)
  rw [← mul_sub,abs_mul,abs_of_nonneg (κ_nn t)]
  apply mul_le_mul_of_nonneg_left _ (κ_nn t)
  convert raw_lip (x-t) (y-t) using 2
  ring

theorem profile_slope (x : ℝ) : |deriv profile x|≤(43:ℝ)/25 := by
  have hd : Differentiable ℝ conv := Even224.conv_smooth.differentiable (by simp)
  have he := ((hd ((1+ε)*x)).hasDerivAt.comp x
    ((hasDerivAt_id x).const_mul (1+ε))).div_const (conv 0)
  have hh : deriv profile x=deriv conv ((1+ε)*x)*(1+ε)/conv 0 := by
    simpa only [mul_one] using he.deriv
  rw [hh,abs_div,abs_mul,abs_of_nonneg (show 0≤1+ε by linarith [ε_pos]),abs_of_pos conv0_pos]
  apply (div_le_iff₀ conv0_pos).mpr
  have hp := norm_deriv_le_of_lipschitz (x₀:=(1+ε)*x) conv_lip
  rw [Real.norm_eq_abs] at hp
  have hb := conv0_lower
  unfold C at hp
  norm_num [ε] at hp hb ⊢
  linarith only [hp,hb]

theorem guard_even224 :
    ∀ᶠ X in atTop, ∀ b, Sized X b →
      0≤Test.norm X (Lane.squared (fun t => profile (t/b))) ∧
      Test.norm X (Lane.squared (fun t => profile (t/b)))≤(87/50)/b := by
  apply Sharp.guard224 Even224.profile_ends (Even224.profile_cost 6) Even224.profile_zero
    (fun _ hx => EvenSign224.profile_deriv_neg hx) (fun x _ => profile_slope x) (by norm_num)
  norm_num [Sharp.eps]

#print axioms guard_even224
end EHReflect.Resolution.EvenSlope224
