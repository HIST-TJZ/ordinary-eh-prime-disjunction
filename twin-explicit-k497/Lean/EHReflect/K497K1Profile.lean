import EHReflect.K497K1Integer
import EHReflect.K497TurnTransfer
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology Set Finset MeasureTheory Grid Four Mirror Weighted Separate Radius
open ABudget
open scoped ContDiff

theorem broadD_formula (x : ℝ) : deriv broad x = -deriv turn ((1/2-2*x)+1/2) := by
  unfold broad
  rw [(profileD (by norm_num : (0:ℝ)<1/2) x).deriv]
  unfold location
  congr 1
  ring

theorem narrowD_formula (x : ℝ) : deriv narrow x = -deriv turn ((7/2-8*x)+1/2) := by
  unfold narrow
  rw [(profileD (by norm_num : (0:ℝ)<1/8) x).deriv]
  unfold location
  congr 1
  ring

theorem narrowD_left (x : ℝ) (hx : x≤5/16) : deriv narrow x= -1 := by
  rw [narrowD_formula,(Sharp.turn_d _).deriv]
  have h : 1≤(7/2-8*x+1/2)-1/2 := by linarith
  rw [(flat_right _ h).1,Real.smoothTransition.one_of_one_le h]
  ring

theorem reflectD_left (x : ℝ) (hx : x≤1/2) : deriv reflect x=(deriv narrow x-1)/2 := by
  rw [(reflectD x).deriv,show deriv narrow (1-x)=0 from profileDZero (by norm_num : (0:ℝ)<1/8) (by linarith)]
  ring

theorem reflectD_relation (x : ℝ) : deriv reflect x = -1-deriv reflect (1-x) := by
  rw [(reflectD x).deriv,(reflectD (1-x)).deriv,show 1-(1-x)=x by ring]
  ring

theorem global_lipschitz {g : ℝ→ℝ} {B : ℝ}
    (hd : ∀ t,HasDerivAt g (deriv g t) t) (hb : ∀ t,|deriv g t|≤B) : ∀ x y,|g x-g y|≤B*|x-y| := by
  intro x y
  simpa only [Real.norm_eq_abs] using (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hd t).differentiableAt) (fun t _ => by rw [Real.norm_eq_abs];exact hb t) (mem_univ y) (mem_univ x)

theorem profileD_lip {η : ℝ} (hη : 0<η) : ∀ x y,|deriv (profile η) x-deriv (profile η) y|≤(52/η)*|x-y| := by
  apply global_lipschitz
  · intro t
    exact (((contDiff_infty_iff_deriv.mp (profile_smooth η)).2).differentiable (by norm_num) t).hasDerivAt
  · intro t
    rw [profile_second hη,turnPoly_eq,show location η t-1/2+1/2=location η t by ring,abs_div,abs_of_pos hη]
    exact div_le_div_of_nonneg_right (turn_small _).2.2 hη.le

theorem broadD_lip : ∀ x y,|deriv broad x-deriv broad y|≤104*|x-y| := by
  intro x y
  have h := profileD_lip (by norm_num : (0:ℝ)<1/2) x y
  norm_num [broad] at h ⊢
  linarith only [h]

theorem reflectD_lip : ∀ x y,|deriv reflect x-deriv reflect y|≤416*|x-y| := by
  intro x y
  have h1 := profileD_lip (by norm_num : (0:ℝ)<1/8) x y
  have h2 := profileD_lip (by norm_num : (0:ℝ)<1/8) (1-x) (1-y)
  change |deriv narrow x-deriv narrow y|≤(52/(1/8))*|x-y| at h1
  change |deriv narrow (1-x)-deriv narrow (1-y)|≤(52/(1/8))*|(1-x)-(1-y)| at h2
  rw [show 1-x-(1-y)= -(x-y) by ring,abs_neg] at h2
  rw [(reflectD x).deriv,(reflectD y).deriv]
  have he : (1/2:ℝ)*(deriv narrow x-1-deriv narrow (1-x))-1/2*(deriv narrow y-1-deriv narrow (1-y)) =
      (1/2)*((deriv narrow x-deriv narrow y)-(deriv narrow (1-x)-deriv narrow (1-y))) := by ring
  rw [he,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  exact (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num : (0:ℝ)≤1/2)).trans (by nlinarith only [h1,h2])

#print axioms broadD_lip
#print axioms reflectD_lip
end EHReflect.Resolution.K497
