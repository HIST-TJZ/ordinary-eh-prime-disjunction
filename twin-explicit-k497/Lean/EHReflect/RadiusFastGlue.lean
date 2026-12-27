import EHReflect.SharpTurn
import EHReflect.RadiusFastExp

/-! Sharper constants from the original elementary quotient identity;
no interval tables or numerical calculus. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Sharp Four

theorem tangent_two_small {u : ℝ} (hu : 0 ≤ u) :
    u^2*Real.exp (-u) ≤ 11/20 := by
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ u/2) (Sharp.tangent (u/2)) 2
  calc
    _ ≤ 4 * (Real.exp (u/2-1))^2 * Real.exp (-u) := by
      have h₁ := mul_le_mul_of_nonneg_right h (Real.exp_pos (-u)).le
      linarith only [h₁]
    _ = 4 * (Real.exp (-1))^2 := by
      rw [mul_assoc,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_nat_mul]
      push_cast
      ring_nf
    _ ≤ 11/20 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le Sharp.exp_small 2)
      (by norm_num : (0:ℝ) ≤ 4)).trans (by norm_num)

theorem glue_slope_small (x : ℝ) : 0 ≤ atom 2 x ∧ atom 2 x ≤ 11/20 := by
  refine ⟨(Sharp.glue_slope x).1,?_⟩
  rcases le_or_gt x 0 with hx|hx
  · rw [atom,expNegInvGlue.zero_of_nonpos hx,mul_zero];norm_num
  rw [atom,expNegInvGlue,if_neg (not_le.mpr hx)]
  exact tangent_two_small (by positivity)

theorem tangent_four_tail {u : ℝ} (hu : 6 ≤ u) :
    u^4*Real.exp (-u) ≤ 4 := by
  have hu' : 0 ≤ u := by linarith
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ u/6) (Sharp.tangent (u/6)) 4
  calc
    _ ≤ 1296 * (Real.exp (u/6-1))^4 * Real.exp (-u) := by
      have h₁ := mul_le_mul_of_nonneg_right h (Real.exp_pos (-u)).le
      linarith only [h₁]
    _ = 1296 * Real.exp (-u/3-4) := by
      rw [mul_assoc,← Real.exp_nat_mul,← Real.exp_add]
      congr 2
      push_cast
      ring
    _ ≤ 1296*Real.exp (-6) := by gcongr; linarith
    _ = 1296*(Real.exp (-1))^6 := by rw [← Real.exp_nat_mul];norm_num
    _ ≤ 4 := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le Sharp.exp_small 6) (by norm_num)).trans (by norm_num)

theorem glue_curve_small (x : ℝ) : |Sharp.curvature x| ≤ 4 := by
  rcases le_or_gt x 0 with hx|hx
  · simp only [Sharp.curvature,atom,expNegInvGlue.zero_of_nonpos hx,mul_zero,zero_mul,
      sub_zero,abs_zero];norm_num
  have hu : 0 < x⁻¹ := by positivity
  have hn : -atom 2 x ≤ Sharp.curvature x := by
    have h := mul_nonneg (mul_nonneg (sq_nonneg (x⁻¹-1)) (sq_nonneg x⁻¹))
      (expNegInvGlue.nonneg x)
    unfold Sharp.curvature atom
    linarith only [h]
  apply abs_le.mpr
  refine ⟨by linarith only [hn,(glue_slope_small x).2],?_⟩
  rw [Sharp.curvature,atom,atom,expNegInvGlue,if_neg (not_le.mpr hx)]
  have he : 0 ≤ Real.exp (-x⁻¹) := (Real.exp_pos _).le
  rcases le_or_gt x⁻¹ 4 with h4|h4
  · have h := mul_nonneg (pow_nonneg hu.le 3) (sub_nonneg.mpr h4)
    have h' := mul_nonneg h he
    have h₄ := Sharp.tangent_four hu.le
    linarith only [h',h₄]
  rcases le_or_gt x⁻¹ 6 with h6|h6
  · have h := mul_nonneg (pow_nonneg hu.le 3) (sub_nonneg.mpr h6)
    have h' := mul_nonneg h he
    have h₄ := Sharp.tangent_four hu.le
    linarith only [h',h₄]
  have h₄ := tangent_four_tail h6.le
  exact (sub_le_self _ (by positivity)).trans h₄

theorem glue_floor {x r C : ℝ} (hr : 0 < r) (hx : r ≤ x)
    (hC : Real.exp r⁻¹ ≤ C) : C⁻¹ ≤ expNegInvGlue x := by
  have hp := hr.trans_le hx
  rw [expNegInvGlue,if_neg (not_le.mpr hp),Real.exp_neg]
  apply inv_anti₀ (Real.exp_pos _)
  exact (Real.exp_le_exp.mpr (inv_anti₀ hr hx)).trans hC

theorem denom_fifth (x : ℝ) : 1/5 ≤ Sharp.den x := by
  have h (y : ℝ) (hy : 1/2 ≤ y) : 1/5 ≤ Sharp.den y := by
    unfold Sharp.den
    rcases le_or_gt (2/3:ℝ) y with hz|hz
    · exact (show (1:ℝ)/5 ≤ (5:ℝ)⁻¹ by norm_num).trans
        ((glue_floor (by norm_num : (0:ℝ)<2/3) hz (by simpa only [show (2/3:ℝ)⁻¹=3/2 by norm_num] using exp_half15)).trans
          (le_add_of_nonneg_right (expNegInvGlue.nonneg _)))
    rcases le_or_gt y (3/5) with h5|h5
    · have h1 := glue_floor (by norm_num : (0:ℝ)<1/2) hy
        (by simpa only [show (1/2:ℝ)⁻¹=2 by norm_num] using exp2_lt8)
      have h2 := glue_floor (by norm_num : (0:ℝ)<2/5)
        (show 2/5 ≤ 1-y by linarith)
        (by simpa only [show (2/5:ℝ)⁻¹=5/2 by norm_num] using exp_half25)
      norm_num at h1 h2
      linarith only [h1,h2]
    have h1 := glue_floor (by norm_num : (0:ℝ)<3/5) h5.le
      (by simpa only [show (3/5:ℝ)⁻¹=5/3 by norm_num] using exp_third5)
    have h2 := glue_floor (by norm_num : (0:ℝ)<1/3)
      (show 1/3 ≤ 1-y by linarith)
      (by simpa only [show (1/3:ℝ)⁻¹=3 by norm_num] using exp3_lt21)
    norm_num at h1 h2
    linarith only [h1,h2]
  rcases le_total (1/2:ℝ) x with hx|hx
  · exact h x hx
  have he := h (1-x) (by linarith)
  simpa only [Sharp.den,sub_sub_cancel,add_comm] using he

theorem second_small (x : ℝ) : |deriv (deriv Real.smoothTransition) x| ≤ 32 := by
  have ht := Real.smoothTransition.nonneg x
  have ht' := sub_nonneg.mpr (Real.smoothTransition.le_one x)
  have ha : |Sharp.alt x| ≤ 11/20 := by
    obtain ⟨h1,h2⟩ := glue_slope_small x
    obtain ⟨h3,h4⟩ := glue_slope_small (1-x)
    unfold Sharp.alt
    exact abs_le.mpr ⟨by linarith only [h1,h4],by linarith only [h2,h3]⟩
  have hh : |deriv (deriv Real.smoothTransition) x*Sharp.den x| ≤ 31/5 := by
    rw [Sharp.second_id]
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_sub _ _) (le_refl _)).trans
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg ht',abs_of_nonneg ht,
      abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    have h := mul_le_mul (Sharp.slope x) ha (abs_nonneg _) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left (glue_curve_small x) ht',
      mul_le_mul_of_nonneg_left (glue_curve_small (1-x)) ht,h]
  rw [abs_mul,abs_of_pos (Sharp.den_pos x)] at hh
  have h := mul_le_mul_of_nonneg_left (denom_fifth x)
    (abs_nonneg (deriv (deriv Real.smoothTransition) x))
  linarith only [hh,h]

theorem decay_tail2 {v : ℝ} (hv : 4 ≤ v) :
    v^2*Real.exp (-v) ≤ 16*Real.exp (-4) := by
  have hv' : 0 ≤ v := by linarith
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ v/4) (Sharp.tangent (v/4)) 2
  calc
    _ ≤ 16*(Real.exp (v/4-1))^2*Real.exp (-v) := by
      have h₁ := mul_le_mul_of_nonneg_right h (Real.exp_pos (-v)).le
      linarith only [h₁]
    _ = 16*Real.exp (-v/2-2) := by
      rw [mul_assoc,← Real.exp_nat_mul,← Real.exp_add]
      congr 2
      push_cast
      ring
    _ ≤ 16*Real.exp (-4) := by gcongr;linarith

theorem slope_tail (t : ℝ) (ht : 3/4 ≤ t) :
    deriv Real.smoothTransition t ≤ 5/3 := by
  rcases lt_or_ge t 1 with h1|h1
  · have hp : 0 < t := by linarith
    have hq : 0 < 1-t := by linarith
    let u := t⁻¹
    let v := (1-t)⁻¹
    have hu : 0 < u := by unfold u;positivity
    have hv : 4 ≤ v := by
      unfold v
      rw [inv_eq_one_div]
      exact (le_div_iff₀ hq).mpr (by linarith)
    have hu' : u ≤ 4/3 := by
      unfold u
      exact (inv_le_iff_one_le_mul₀ hp).mpr (by linarith)
    have hp' : 0 < Real.exp (-u) := Real.exp_pos _
    have hq' : 0 < Real.exp (-v) := Real.exp_pos _
    rw [Sharp.formula,expNegInvGlue,expNegInvGlue,
      if_neg (not_le.mpr hp),if_neg (not_le.mpr hq)]
    change (u^2+v^2)*Real.exp (-u)*Real.exp (-v)/(Real.exp (-u)+Real.exp (-v))^2 ≤ _
    have hi : 0 < (Real.exp (-u)+Real.exp (-v))^2 := by positivity
    have hden : (Real.exp (-u))^2 ≤ (Real.exp (-u)+Real.exp (-v))^2 :=
      pow_le_pow_left₀ hp'.le (le_add_of_nonneg_right hq'.le) 2
    calc
      _ ≤ (u^2+v^2)*Real.exp (-u)*Real.exp (-v)/(Real.exp (-u))^2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (u^2+v^2)*Real.exp u*Real.exp (-v) := by
        rw [Real.exp_neg]
        field_simp
        ring
      _ ≤ ((4/3:ℝ)^2+v^2)*Real.exp (4/3)*Real.exp (-v) := by
        gcongr
      _ = Real.exp (4/3)*((4/3:ℝ)^2*Real.exp (-v)+v^2*Real.exp (-v)) := by ring
      _ ≤ Real.exp (4/3)*((4/3:ℝ)^2*Real.exp (-4)+16*Real.exp (-4)) := by
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith : -v≤-4)) (by norm_num))
          (decay_tail2 hv)) (Real.exp_pos _).le
      _ = (160/9:ℝ)*Real.exp (-8/3) := by
        rw [show (160/9:ℝ)=(4/3)^2+16 by norm_num]
        rw [← add_mul,← mul_assoc,mul_comm (Real.exp (4/3)) _,mul_assoc,
          ← Real.exp_add]
        norm_num
      _ ≤ 5/3 := by
        rw [show (-8/3:ℝ)=-(8/3) by ring,Real.exp_neg,← div_eq_mul_inv]
        apply (div_le_iff₀ (Real.exp_pos _)).mpr
        linarith only [exp8third]
  have he : 1-t ≤ 0 := by linarith
  rw [Sharp.formula,expNegInvGlue.zero_of_nonpos he]
  norm_num

theorem flat_left (x : ℝ) (hx : x ≤ 0) :
    deriv Real.smoothTransition x = 0 ∧ deriv (deriv Real.smoothTransition) x = 0 := by
  have hs : deriv Real.smoothTransition x = 0 := by
    rw [Sharp.formula,expNegInvGlue.zero_of_nonpos hx]
    simp
  refine ⟨hs,?_⟩
  have hh := Sharp.second_id x
  rw [hs,Real.smoothTransition.zero_of_nonpos hx] at hh
  simp only [Sharp.curvature,atom,expNegInvGlue.zero_of_nonpos hx,mul_zero,zero_mul,sub_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_right (Sharp.den_pos x).ne'

theorem flat_right (x : ℝ) (hx : 1 ≤ x) :
    deriv Real.smoothTransition x = 0 ∧ deriv (deriv Real.smoothTransition) x = 0 := by
  have hx' : 1-x ≤ 0 := by linarith
  have hs : deriv Real.smoothTransition x = 0 := by
    rw [Sharp.formula,expNegInvGlue.zero_of_nonpos hx']
    simp
  refine ⟨hs,?_⟩
  have hh := Sharp.second_id x
  rw [hs,Real.smoothTransition.one_of_one_le hx] at hh
  simp only [Sharp.curvature,atom,expNegInvGlue.zero_of_nonpos hx',mul_zero,zero_mul,sub_zero,
    sub_self,one_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_right (Sharp.den_pos x).ne'

theorem turn_small (x : ℝ) :
    0 ≤ deriv turn x ∧ deriv turn x ≤ 7/2 ∧ |deriv (deriv turn) x| ≤ 52 := by
  rw [(Sharp.turn_d x).deriv,(Sharp.turn_dd x).deriv]
  rcases le_or_gt x (1/2) with hx|hx
  · have h := flat_left (x-1/2) (by linarith)
    rw [h.1,h.2,Real.smoothTransition.zero_of_nonpos (by linarith : x-1/2≤0)]
    norm_num
  rcases le_or_gt (3/2:ℝ) x with hy|hy
  · have h := flat_right (x-1/2) (by linarith)
    rw [h.1,h.2,Real.smoothTransition.one_of_one_le (by linarith : 1≤x-1/2)]
    norm_num
  have hx' : 0 ≤ x := by linarith
  refine ⟨add_nonneg (Real.smoothTransition.nonneg _) (mul_nonneg hx' (Sharp.monotone_slope _)),?_,?_⟩
  · rcases le_or_gt x (5/4) with hz|hz
    · have h := (abs_le.mp (Sharp.slope (x-1/2))).2
      have hh := mul_le_mul hz h (Sharp.monotone_slope _) (by norm_num)
      linarith only [hh,Real.smoothTransition.le_one (x-1/2)]
    have h := slope_tail (x-1/2) (by linarith)
    have hh := mul_le_mul hy.le h (Sharp.monotone_slope _) (by norm_num)
    linarith only [hh,Real.smoothTransition.le_one (x-1/2)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg hx']
  exact (add_le_add (mul_le_mul_of_nonneg_left (Sharp.slope _) (by norm_num))
    (mul_le_mul hy.le (second_small _) (abs_nonneg _) (by norm_num))).trans (by norm_num)

#print axioms turn_small
#print axioms slope_tail
#print axioms second_small
end EHReflect.Resolution.Radius
