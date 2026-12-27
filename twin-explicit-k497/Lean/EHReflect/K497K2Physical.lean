import EHReflect.K497Projected
import EHReflect.K497K1Profile
import EHReflect.K497K2SlopeData
noncomputable section
namespace EHReflect.Resolution.K497
open ABudget Leibniz Four Filter Topology Set
set_option maxHeartbeats 2000000
def physScale (s : Bool) : ℝ := if s then 8 else 2
def physLoc (s : Bool) (x : ℝ) := (physScale s-1)/2-physScale s*x

theorem first_formula (s : Bool) {x : ℝ} (hx : x≤1/2) :
    D 1 (projectedF s) x=normalizedSlope (physLoc s x) := by
  rw [projected_first_left s hx]
  cases s
  · change (1/2:ℝ)*deriv broad x=_
    rw [broadD_formula]
    unfold normalizedSlope physLoc physScale
    norm_num
  · change (1/2:ℝ)*deriv narrow x=_
    rw [narrowD_formula]
    unfold normalizedSlope physLoc physScale
    norm_num

theorem second_formula (s : Bool) {x : ℝ} (hx : x≤1/2) :
    D 2 (projectedF s) x=(physScale s/2)*turnPoly (physLoc s x) := by
  rw [projected_second_left s hx]
  cases s
  · change (1/2:ℝ)*deriv (deriv (profile (1/2))) x=_
    rw [profile_second (by norm_num : (0:ℝ)<1/2)]
    unfold location physLoc physScale
    norm_num
    ring
  · change (1/2:ℝ)*deriv (deriv (profile (1/8))) x=_
    rw [profile_second (by norm_num : (0:ℝ)<1/8)]
    unfold location physLoc physScale
    norm_num
    ring

theorem normalizedSlope_deriv (z : ℝ) : HasDerivAt normalizedSlope (-(1/2:ℝ)*turnPoly z) z := by
  obtain ⟨_,hc⟩ := contDiff_infty_iff_deriv.mp turn_smooth
  obtain ⟨hd,_⟩ := contDiff_infty_iff_deriv.mp hc
  have h := (((hd (z+1/2)).hasDerivAt.comp z ((hasDerivAt_id' z).add_const (1/2))).const_mul (-(1/2:ℝ)))
  simpa only [normalizedSlope,turnPoly_eq,mul_one] using h

theorem slope_local_lip {a b c x y : ℝ} (hc : ∀ z∈Icc a b,|turnPoly z|≤c)
    (hx : x∈Icc a b) (hy : y∈Icc a b) :
    |normalizedSlope x-normalizedSlope y|≤(c/2)*|x-y| := by
  simpa only [Real.norm_eq_abs] using (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
    (fun z _=>(normalizedSlope_deriv z).differentiableAt)
    (fun z hz=>by rw [Real.norm_eq_abs,(normalizedSlope_deriv z).deriv,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
                  linarith only [hc z hz])
    hy hx

theorem normalized_left {z : ℝ} (hz : z≤0) : normalizedSlope z=0 := by
  unfold normalizedSlope
  rw [(Sharp.turn_d _).deriv,show z+1/2-1/2=z by ring]
  rw [Real.smoothTransition.zero_of_nonpos hz,(Radius.flat_left _ hz).1]
  ring

theorem normalized_right {z : ℝ} (hz : 1≤z) : normalizedSlope z= -(1/2:ℝ) := by
  unfold normalizedSlope
  rw [(Sharp.turn_d _).deriv,show z+1/2-1/2=z by ring]
  rw [Real.smoothTransition.one_of_one_le hz,(Radius.flat_right _ hz).1]
  ring

theorem turn_zeroL {z : ℝ} (hz : z≤0) : turnPoly z=0 := by
  rcases hz.lt_or_eq with h|h
  · exact turnPoly_left h
  subst z
  unfold turnPoly
  change (0+1/2:ℝ)*deriv (deriv Real.smoothTransition) 0+2*deriv Real.smoothTransition 0=0
  rw [(Radius.flat_left 0 le_rfl).1,(Radius.flat_left 0 le_rfl).2]
  ring

theorem turn_zeroR {z : ℝ} (hz : 1≤z) : turnPoly z=0 := by
  rcases hz.lt_or_eq with h|h
  · exact turnPoly_right h
  subst z
  unfold turnPoly
  change (1+1/2:ℝ)*deriv (deriv Real.smoothTransition) 1+2*deriv Real.smoothTransition 1=0
  rw [(Radius.flat_right 1 le_rfl).1,(Radius.flat_right 1 le_rfl).2]
  ring
#print axioms slope_local_lip
end EHReflect.Resolution.K497
