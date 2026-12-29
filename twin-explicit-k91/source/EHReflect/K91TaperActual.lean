import EHReflect.K91BroadEnergyActual
import EHReflect.K91TaperBounds
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff
open Arithmetic.Hybrid91 (taper taper_smooth taper_bounds taperPrime_bound91 taperDouble_bound91)
def trimArg91 (t : ℝ) := 839/1000+(76/25)*(t-1/5)
def trim91 (t : ℝ) := taper (trimArg91 t)
def broadK091 (t : ℝ) := trim91 t*broadK91 t
def broadH91 (t : ℝ) := broadK91 t-broadK091 t

theorem trimArg_hd91 (t : ℝ) : HasDerivAt trimArg91 (76/25) t := by
  convert (((hasDerivAt_id t).sub_const (1/5)).const_mul (76/25)).const_add (839/1000) using 1 <;> simp [trimArg91]
theorem trim_smooth91 : ContDiff ℝ ∞ trim91 := taper_smooth.comp
  (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))

theorem trim_one91 {t : ℝ} (h : t≤1/5+1/10^7) : trim91 t=1 := by
  apply Arithmetic.Hybrid91.taper_one
  unfold trimArg91 Arithmetic.Hybrid91.left Resolution.Base224.ε
  linarith only [h]

theorem trim_zero91 {t : ℝ} (h : 1/4≤t) : trim91 t=0 := by
  apply Arithmetic.Hybrid91.taper_zero
  unfold trimArg91 Arithmetic.Hybrid91.right Resolution.Base224.ε
  linarith only [h]

theorem trim_bounds91 (t : ℝ) : 0≤trim91 t ∧ trim91 t≤1 := taper_bounds _

theorem trim_hd91 (t : ℝ) : HasDerivAt trim91 ((deriv taper (trimArg91 t))*(76/25)) t :=
   ((taper_smooth.differentiable (by simp) _).hasDerivAt.comp _ (trimArg_hd91 t))

theorem trim_d91 (t : ℝ) : |deriv trim91 t|≤40 := by
  rw [(trim_hd91 t).deriv,abs_mul,abs_of_nonneg (show (0:ℝ)≤76/25 by norm_num)]
  have h := mul_le_mul_of_nonneg_right (taperPrime_bound91 (trimArg91 t)) (show (0:ℝ)≤76/25 by norm_num)
  linarith only [h]

theorem trim_hdd91 (t : ℝ) : HasDerivAt (deriv trim91)
    ((deriv (deriv taper) (trimArg91 t))*(76/25)^2) t := by
  rw [show deriv trim91=(fun t=>(deriv taper (trimArg91 t))*(76/25)) from funext (fun x=>(trim_hd91 x).deriv)]
  have hs := (contDiff_infty_iff_deriv.mp taper_smooth).2
  convert (((hs.differentiable (by simp) _).hasDerivAt.comp _ (trimArg_hd91 t)).mul_const (76/25)) using 1 <;> ring

theorem trim_dd91 (t : ℝ) : |deriv (deriv trim91) t|≤2800 := by
  rw [(trim_hdd91 t).deriv,abs_mul,abs_of_nonneg (show (0:ℝ)≤(76/25)^2 by norm_num)]
  have h := mul_le_mul_of_nonneg_right (taperDouble_bound91 (trimArg91 t)) (show (0:ℝ)≤(76/25)^2 by norm_num)
  linarith only [h]

theorem trim_dzero91 {t : ℝ} (ht : t<1/5+1/10^7) : deriv trim91 t=0 := by
  apply HasDerivAt.deriv
  apply (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq
  exact (gt_mem_nhds ht).mono fun y hy=>trim_one91 hy.le

theorem trim_ddzero91 {t : ℝ} (ht : t<1/5+1/10^7) : deriv (deriv trim91) t=0 := by
  apply HasDerivAt.deriv
  apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
  exact (gt_mem_nhds ht).mono fun y hy=>trim_dzero91 hy

theorem broadH_smooth91 : ContDiff ℝ ∞ broadH91 :=
  broadKsmooth91.sub (trim_smooth91.mul broadKsmooth91)

theorem broadH_eq91 (t : ℝ) : broadH91 t=(1-trim91 t)*broadK91 t := by
  unfold broadH91 broadK091
  ring

theorem broadH_d91 (t : ℝ) : deriv broadH91 t=
    -(deriv trim91 t)*broadK91 t+(1-trim91 t)*deriv broadK91 t := by
  rw [show broadH91=(fun t=>(1-trim91 t)*broadK91 t) from funext broadH_eq91]
  exact (((hasDerivAt_const t (1:ℝ)).sub
    ((trim_smooth91.differentiable (by simp) t).hasDerivAt)).mul
    ((broadKsmooth91.differentiable (by simp) t).hasDerivAt)).deriv.trans (by ring)

theorem broadH_dd91 (t : ℝ) : deriv (deriv broadH91) t=
    -(deriv (deriv trim91) t)*broadK91 t-2*deriv trim91 t*deriv broadK91 t+(1-trim91 t)*deriv (deriv broadK91) t := by
  rw [show deriv broadH91=(fun t=>-(deriv trim91 t)*broadK91 t+(1-trim91 t)*deriv broadK91 t) from funext broadH_d91]
  have hs := ((broadKsmooth91.differentiable (by simp) t).hasDerivAt)
  have hss := (((contDiff_infty_iff_deriv.mp broadKsmooth91).2).differentiable (by simp) t).hasDerivAt
  have hC := ((trim_smooth91.differentiable (by simp) t).hasDerivAt)
  have hCC := (((contDiff_infty_iff_deriv.mp trim_smooth91).2).differentiable (by simp) t).hasDerivAt
  exact ((hCC.neg.mul hs).add (((hasDerivAt_const t (1:ℝ)).sub hC).mul hss)).deriv.trans (by ring)

theorem broadH_dzero91 {t : ℝ} (ht : t≤1/5) : deriv broadH91 t=0 := by
  have H : t<1/5+1/10^7 := by linarith only [ht]
  rw [broadH_d91,trim_dzero91 H,trim_one91 H.le]
  ring

theorem broadH_ddzero91 {t : ℝ} (ht : t≤1/5) : deriv (deriv broadH91) t=0 := by
  have H : t<1/5+1/10^7 := by linarith only [ht]
  rw [broadH_dd91,trim_ddzero91 H,trim_dzero91 H,trim_one91 H.le]
  ring

theorem broadH_dbound91 {t : ℝ} (ht : 1/5≤t) : |deriv broadH91 t|≤105*broadG91 t := by
  have hh : broadHi91≤t := (by norm_num [broadHi91] : broadHi91≤1/5).trans ht
  rw [broadH_d91,broadK91,broadMixed_zero91 hh,sub_zero,broadKPrime_hi91 hh]
  have h0 := trim_bounds91 t
  have hG : 0≤broadG91 t := (Real.exp_pos _).le
  have H := abs_add_le (-(deriv trim91 t)*broadG91 t) ((1-trim91 t)*(-65*broadG91 t))
  simp only [abs_mul,abs_neg,abs_of_nonneg hG,abs_of_nonneg (sub_nonneg.mpr h0.2),abs_of_nonneg (show (0:ℝ)≤65 by norm_num)] at H
  apply H.trans
  have h1 := mul_le_mul_of_nonneg_right (trim_d91 t) hG
  have h2 := mul_le_mul_of_nonneg_right (show 1-trim91 t≤1 by linarith only [h0.1]) hG
  nlinarith only [h1,h2]

theorem broadH_ddbound91 {t : ℝ} (ht : 1/5≤t) : |deriv (deriv broadH91) t|≤12225*broadG91 t := by
  have hh : broadHi91≤t := (by norm_num [broadHi91] : broadHi91≤1/5).trans ht
  rw [broadH_dd91,broadK91,broadMixed_zero91 hh,sub_zero,broadKPrime_hi91 hh,broadKDouble_hi91 hh]
  have h0 := trim_bounds91 t
  have hG : 0≤broadG91 t := (Real.exp_pos _).le
  -- Triangle inequality with all three summands, simplified on nonnegative factors.
  calc
    _ ≤ |-(deriv (deriv trim91) t)*broadG91 t|+
      |2*deriv trim91 t*(-65*broadG91 t)|+
      |(1-trim91 t)*(65^2*broadG91 t)| := by
        exact (abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)
    _ ≤ _ := by
      simp only [abs_mul,abs_neg,abs_of_nonneg hG,abs_of_nonneg (sub_nonneg.mpr h0.2),
        abs_of_nonneg (show (0:ℝ)≤65 by norm_num),abs_of_nonneg (show (0:ℝ)≤2 by norm_num),
        abs_of_nonneg (show (0:ℝ)≤65^2 by norm_num)]
      have h1 := mul_le_mul_of_nonneg_right (trim_dd91 t) hG
      have h2 := mul_le_mul_of_nonneg_right (trim_d91 t) hG
      have h3 := mul_le_mul_of_nonneg_right (show 1-trim91 t≤1 by linarith only [h0.1]) hG
      nlinarith only [h1,h2,h3]
#print axioms broadH_dbound91
#print axioms broadH_ddbound91
end EHReflect
