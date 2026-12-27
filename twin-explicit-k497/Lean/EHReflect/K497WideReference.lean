import EHReflect.K497WideProfile
import EHReflect.RadiusRankReferenceBound
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Set Finset
open Four Mirror Weighted Moments
open scoped ContDiff

theorem profileD {η : ℝ} (hη : 0<η) (x : ℝ) :
    HasDerivAt (Four.profile η) (-deriv turn (location η x)) x := by
  obtain ⟨hd,_⟩ := contDiff_infty_iff_deriv.mp turn_smooth
  convert (((hd (location η x)).hasDerivAt.comp x (loc_deriv η x)).const_mul η) using 1
  field_simp
  ring

theorem profileRange {η : ℝ} (hη : 0<η) (x : ℝ) :
    -7/2≤deriv (Four.profile η) x ∧ deriv (Four.profile η) x≤0 := by
  rw [(profileD hη x).deriv]
  have h := Radius.turn_small (location η x)
  constructor <;> linarith only [h.1,h.2.1]

theorem profileDZero {η x : ℝ} (hη : 0<η) (hx : 1/2-η/2≤x) :
    deriv (Four.profile η) x=0 := by
  rw [(profileD hη x).deriv,(Sharp.turn_d _).deriv]
  have h : location η x≤1/2 := (div_le_iff₀ hη).mpr (by linarith)
  rw [(Radius.flat_left _ (by linarith : location η x-1/2≤0)).1,
    Real.smoothTransition.zero_of_nonpos (by linarith : location η x-1/2≤0)]
  ring

theorem profileEnergy {η : ℝ} (hη : 0<η) :
    EHReflect.energy 1 (deriv (Four.profile η))≤(7/2)*(Four.profile η 0-Four.profile η 1) := by
  let F := Four.profile η
  let g := deriv F
  have hg : Continuous g := (contDiff_infty_iff_deriv.mp (profile_smooth η)).2.continuous
  have hD (x : ℝ) : HasDerivAt F (g x) x :=
    ((profile_smooth η).differentiable (by norm_num) x).hasDerivAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun x _ => hD x) (hg.intervalIntegrable 0 1)
  have hh := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ)≤1)
    ((hg.pow 2).intervalIntegrable 0 1)
    ((continuous_const.mul hg : Continuous (fun x=>-(7/2:ℝ)*g x)).intervalIntegrable 0 1)
    (fun x hx => by
      obtain ⟨h1,h2⟩ := profileRange hη x
      change g x^2≤-(7/2)*g x
      have hp := mul_nonneg (show 0≤-g x by linarith only [h2]) (show 0≤g x+7/2 by linarith only [h1])
      nlinarith only [hp])
  rw [intervalIntegral.integral_const_mul,he] at hh
  unfold EHReflect.energy
  linarith only [hh]

theorem narrowZeroAt : narrow 0=1/2 := by
  rw [narrow,profile_linear (by norm_num : (0:ℝ)<1/8) (by norm_num)]
  norm_num
theorem broadZeroAt : broad 0=1/4 := by
  unfold broad Four.profile turn location
  norm_num [midValue]
theorem narrowEnergy : EHReflect.energy 1 (deriv narrow)≤7/4 := by
  have h := profileEnergy (by norm_num : (0:ℝ)<1/8)
  change EHReflect.energy 1 (deriv narrow)≤(7/2)*(narrow 0-narrow 1) at h
  rw [narrowZeroAt,narrowZero (by norm_num : (7:ℝ)/16≤1)] at h
  linarith only [h]
theorem broadEnergy : EHReflect.energy 1 (deriv broad)≤7/8 := by
  have h := profileEnergy (by norm_num : (0:ℝ)<1/2)
  change EHReflect.energy 1 (deriv broad)≤(7/2)*(broad 0-broad 1) at h
  rw [broadZeroAt,broadZero (by norm_num : (1:ℝ)/4≤1)] at h
  linarith only [h]

theorem reflectD (x : ℝ) : HasDerivAt reflect
    ((1/2:ℝ)*(deriv narrow x-1-deriv narrow (1-x))) x := by
  have f (t : ℝ) : HasDerivAt narrow (deriv narrow t) t :=
    (narrowSmooth.differentiable (by norm_num) t).hasDerivAt
  have h := ((f x).add (((hasDerivAt_id' x).const_sub (1/2:ℝ)).add
    ((f (1-x)).comp x ((hasDerivAt_id' x).const_sub (1:ℝ))))).const_mul (1/2:ℝ)
  convert h using 1 <;> ring

theorem broadRegular : Regular broad := by
  refine ⟨broadSmooth,fun _ hx => broadBound hx,?_⟩
  intro x
  obtain ⟨h1,h2⟩ := profileRange (by norm_num : (0:ℝ)<1/2) x
  change -7/2≤deriv broad x at h1
  change deriv broad x≤0 at h2
  exact abs_le.mpr ⟨by linarith only [h1],by linarith only [h2]⟩
theorem reflectRegular : Regular reflect := by
  refine ⟨reflectSmooth,fun _ hx=>reflectBound hx,?_⟩
  intro x
  rw [(reflectD x).deriv]
  obtain ⟨h1,h2⟩ := profileRange (by norm_num : (0:ℝ)<1/8) x
  obtain ⟨h3,h4⟩ := profileRange (by norm_num : (0:ℝ)<1/8) (1-x)
  change -7/2≤deriv narrow x at h1
  change deriv narrow x≤0 at h2
  change -7/2≤deriv narrow (1-x) at h3
  change deriv narrow (1-x)≤0 at h4
  exact abs_le.mpr ⟨by linarith only [h1,h4],by linarith only [h2,h3]⟩
theorem narrowDisjoint (x : ℝ) : deriv narrow x*deriv narrow (1-x)=0 := by
  rcases le_total x (1/2:ℝ) with hx|hx
  · rw [show deriv narrow (1-x)=0 from profileDZero (by norm_num : (0:ℝ)<1/8) (by linarith),mul_zero]
  · rw [show deriv narrow x=0 from profileDZero (by norm_num : (0:ℝ)<1/8) (by linarith),zero_mul]
theorem reflectEnergy : EHReflect.energy 1 (deriv reflect)≤9/8 := by
  let g := deriv narrow
  have hg : Continuous g := (contDiff_infty_iff_deriv.mp narrowSmooth).2.continuous
  have hh : Continuous (fun x => g (1-x)) := hg.comp (continuous_const.sub continuous_id)
  have hgm : Continuous (fun x=>2*g x) := continuous_const.mul hg
  have hhm : Continuous (fun x=>2*g (1-x)) := continuous_const.mul hh
  have eq (x : ℝ) : (deriv reflect x)^2 =
      (1/4:ℝ)*(g x^2+g (1-x)^2+1-2*g x+2*g (1-x)) := by
    rw [(reflectD x).deriv];change ((1/2:ℝ)*(g x-1-g (1-x)))^2 = _
    nlinarith only [show g x*g (1-x)=0 from narrowDisjoint x]
  have h1 := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1) (fun x=>g x^2) 1
  have h2 := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1) g 1
  simp only [sub_self,sub_zero] at h1 h2
  have he := narrowEnergy
  change (∫ x in (0:ℝ)..1,g x^2)≤7/4 at he
  unfold EHReflect.energy
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      ((((hg.pow 2).add (hh.pow 2)).add continuous_const).sub hgm |>.intervalIntegrable _ _)
      (hhm.intervalIntegrable _ _),
    intervalIntegral.integral_sub
      (((hg.pow 2).add (hh.pow 2)).add continuous_const |>.intervalIntegrable _ _)
      (hgm.intervalIntegrable _ _),
    intervalIntegral.integral_add (((hg.pow 2).add (hh.pow 2)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_add ((hg.pow 2).intervalIntegrable _ _) ((hh.pow 2).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    h1,h2]
  norm_num
  linarith only [he]

#print axioms broadEnergy
#print axioms reflectEnergy
end EHReflect.Resolution.K497
