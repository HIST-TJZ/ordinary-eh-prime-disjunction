import EHReflect.WeightEnergy
import EHReflect.RadiusFastGlue

/-! The partner reference is an ordinary derivative-square integral. The
actual narrow transition bands pay their true length, not a global 8². -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Set Finset
open Four Mirror Weighted Moments
open scoped ContDiff

theorem refApproxD (n : ℕ) (x : ℝ) :
    HasDerivAt (approximant n) (-deriv turn (location (width n) x)) x := by
  obtain ⟨hd,_⟩ := contDiff_infty_iff_deriv.mp turn_smooth
  have he := ((hd (location (width n) x)).hasDerivAt.comp x
    (loc_deriv (width n) x)).const_mul (width n)
  convert he using 1
  have := width_pos n
  field_simp
  ring

theorem refApproxRange (n : ℕ) (x : ℝ) :
    -7/2≤deriv (approximant n) x ∧ deriv (approximant n) x≤0 := by
  rw [(refApproxD n x).deriv]
  have h := turn_small (location (width n) x)
  constructor <;> linarith only [h.1,h.2.1]

theorem refApproxZero {n : ℕ} {x : ℝ} (hx : 1/2-width n/2≤x) :
    deriv (approximant n) x=0 := by
  rw [(refApproxD n x).deriv,(Sharp.turn_d _).deriv]
  have h : location (width n) x≤1/2 := (div_le_iff₀ (width_pos n)).mpr (by linarith)
  rw [(flat_left _ (by linarith : location (width n) x-1/2≤0)).1,
    Real.smoothTransition.zero_of_nonpos (by linarith : location (width n) x-1/2≤0)]
  ring

theorem refApproxLinear {n : ℕ} {x : ℝ} (hx : x≤1/2-3*width n/2) :
    deriv (approximant n) x= -1 := by
  rw [(refApproxD n x).deriv,(Sharp.turn_d _).deriv]
  have h : 3/2≤location (width n) x := (le_div_iff₀ (width_pos n)).mpr (by linarith)
  rw [(flat_right _ (by linarith : 1≤location (width n) x-1/2)).1,
    Real.smoothTransition.one_of_one_le (by linarith : 1≤location (width n) x-1/2)]
  ring

theorem refSymD (n : ℕ) (x : ℝ) :
    deriv (sym n) = fun x => (1/2:ℝ)*(deriv (approximant n) x-1-deriv (approximant n) (1-x)) := by
  have f (t : ℝ) : HasDerivAt (approximant n) (deriv (approximant n) t) t := by
    rw [(refApproxD n t).deriv]
    exact refApproxD n t
  funext t
  have h := ((f t).add (((hasDerivAt_id' t).const_sub (1/2:ℝ)).add
    ((f (1-t)).comp t ((hasDerivAt_id' t).const_sub (1:ℝ))))).const_mul (1/2:ℝ)
  convert h.deriv using 1 <;> ring

theorem interval_sq_bound {g : ℝ → ℝ} (hg : Continuous g) {a b B : ℝ}
    (hab : a≤b) (hB : ∀ x ∈ Icc a b, |g x|≤B) :
    (∫ x in a..b,(g x)^2)≤(b-a)*B^2 := by
  have he := intervalIntegral.integral_mono_on (μ:=volume) hab
    ((hg.pow 2).intervalIntegrable a b) (continuous_const.intervalIntegrable a b)
      (fun x hx => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x hx) 2)
  simpa [intervalIntegral.integral_const] using he

theorem refRightEnergy : EHReflect.energy 1 (deriv (approximant 0)) ≤ 2 := by
  let g := deriv (approximant 0)
  have hg : Continuous g := (contDiff_infty_iff_deriv.mp (rightRegular 0).smooth).2.continuous
  have ha (x : ℝ) (hx : x≤13/32) : |g x|≤1 := by
    unfold g
    rw [refApproxLinear (by norm_num [width,dy]; exact hx)]
    norm_num
  have hb (x : ℝ) : |g x|≤7/2 := by
    unfold g
    obtain ⟨h1,h2⟩ := refApproxRange 0 x
    exact abs_le.mpr ⟨by linarith only [h1],by linarith only [h2]⟩
  have hc (x : ℝ) (hx : 15/32≤x) : |g x|≤1 := by
    unfold g
    rw [refApproxZero (by norm_num [width,dy]; exact hx)]
    norm_num
  have h1 := interval_sq_bound hg (show (0:ℝ)≤13/32 by norm_num) (fun x hx => ha x hx.2)
  have h2 := interval_sq_bound hg (show (13/32:ℝ)≤15/32 by norm_num) (fun x _ => hb x)
  have h3 := interval_sq_bound hg (show (15/32:ℝ)≤1 by norm_num) (fun x hx => hc x hx.1)
  change (∫ x in (0:ℝ)..1,(g x)^2)≤2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hg.pow 2).intervalIntegrable 0 (15/32)) ((hg.pow 2).intervalIntegrable (15/32) 1),
    ← intervalIntegral.integral_add_adjacent_intervals
    ((hg.pow 2).intervalIntegrable 0 (13/32)) ((hg.pow 2).intervalIntegrable (13/32) (15/32))]
  linarith only [h1,h2,h3]

theorem refLeftEnergy : EHReflect.energy 1 (deriv (sym 2)) ≤ 2 := by
  let g := deriv (sym 2)
  have hg : Continuous g := (contDiff_infty_iff_deriv.mp (leftRegular 2).smooth).2.continuous
  have ha (x : ℝ) (hx : x≤61/128) : |g x|≤1 := by
    unfold g
    rw [refSymD 2 x]
    change |(1/2:ℝ)*(deriv (approximant 2) x-1-deriv (approximant 2) (1-x))|≤1
    rw [refApproxLinear (n:=2) (x:=x) (by norm_num [width,dy];exact hx),
      refApproxZero (n:=2) (x:=1-x) (by norm_num [width,dy];linarith)]
    norm_num
  have hb (x : ℝ) : |g x|≤9/4 := by
    unfold g
    rw [refSymD 2 x]
    change |(1/2:ℝ)*(deriv (approximant 2) x-1-deriv (approximant 2) (1-x))|≤9/4
    obtain ⟨h1,h2⟩ := refApproxRange 2 x
    obtain ⟨h3,h4⟩ := refApproxRange 2 (1-x)
    exact abs_le.mpr ⟨by linarith only [h1,h4],by linarith only [h2,h3]⟩
  have hc (x : ℝ) (hx1 : 63/128≤x) (hx2 : x≤65/128) : |g x|≤1 := by
    unfold g
    rw [refSymD 2 x]
    change |(1/2:ℝ)*(deriv (approximant 2) x-1-deriv (approximant 2) (1-x))|≤1
    rw [refApproxZero (n:=2) (x:=x) (by norm_num [width,dy];linarith only [hx1]),
      refApproxZero (n:=2) (x:=1-x) (by norm_num [width,dy];linarith)]
    norm_num
    exact (abs_le.mpr (by norm_num : -(1:ℝ)≤1/2 ∧ (1/2:ℝ)≤1))
  have hd (x : ℝ) (hx : 67/128≤x) : |g x|≤1 := by
    unfold g
    rw [refSymD 2 x]
    change |(1/2:ℝ)*(deriv (approximant 2) x-1-deriv (approximant 2) (1-x))|≤1
    rw [refApproxZero (n:=2) (x:=x) (by norm_num [width,dy];linarith),
      refApproxLinear (n:=2) (x:=1-x) (by norm_num [width,dy];linarith)]
    norm_num
  have h1 := interval_sq_bound hg (show (0:ℝ)≤61/128 by norm_num) (fun x hx => ha x hx.2)
  have h2 := interval_sq_bound hg (show (61/128:ℝ)≤63/128 by norm_num) (fun x _ => hb x)
  have h3 := interval_sq_bound hg (show (63/128:ℝ)≤65/128 by norm_num) (fun x hx => hc x hx.1 hx.2)
  have h4 := interval_sq_bound hg (show (65/128:ℝ)≤67/128 by norm_num) (fun x _ => hb x)
  have h5 := interval_sq_bound hg (show (67/128:ℝ)≤1 by norm_num) (fun x hx => hd x hx.1)
  change (∫ x in (0:ℝ)..1,(g x)^2)≤2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hg.pow 2).intervalIntegrable 0 (67/128)) ((hg.pow 2).intervalIntegrable (67/128) 1),
    ← intervalIntegral.integral_add_adjacent_intervals
    ((hg.pow 2).intervalIntegrable 0 (65/128)) ((hg.pow 2).intervalIntegrable (65/128) (67/128)),
    ← intervalIntegral.integral_add_adjacent_intervals
    ((hg.pow 2).intervalIntegrable 0 (63/128)) ((hg.pow 2).intervalIntegrable (63/128) (65/128)),
    ← intervalIntegral.integral_add_adjacent_intervals
    ((hg.pow 2).intervalIntegrable 0 (61/128)) ((hg.pow 2).intervalIntegrable (61/128) (63/128))]
  linarith only [h1,h2,h3,h4,h5]

theorem referenceSmall {F : ℝ → ℝ} (h : Regular F) (he : EHReflect.energy 1 (deriv F) ≤ 2)
    {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (∑ i ∈ range n, natInt i b 1 (rankSq F)) ≤ 2 := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp h.smooth
  exact (refSq_bound hb zero_lt_one le_rfl h.cost.profile (fun x => (hd x).hasDerivAt)
    hc.continuous n).trans he

#print axioms refRightEnergy
#print axioms refLeftEnergy
#print axioms referenceSmall
end EHReflect.Resolution.Radius
