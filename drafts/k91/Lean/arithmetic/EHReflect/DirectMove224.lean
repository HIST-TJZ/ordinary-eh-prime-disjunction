import EHReflect.UniformBoard224
import EHReflect.MovedAbsolute
noncomputable section
namespace EHReflect.Arithmetic.DirectMark224
open Short Finset Limit Filter Topology MeasureTheory
open scoped ContDiff

theorem physical_slide_deriv {H : ℝ→ℝ} (hc : ContDiff ℝ ∞ H)
    (X T : ℕ) (g t : ℝ) :
    HasDerivAt (fun u=>sieve (Real.log X) (slide H (u*g)) T)
      (g*sieve (Real.log X) (slide (deriv H) (t*g)) T) t := by
  have hd := (contDiff_infty_iff_deriv.mp hc).1
  have hh := (slide_weight (F:=H) (G:=deriv H) (fun x=>(hd x).hasDerivAt) X T 1 (t*g)).comp t
    ((hasDerivAt_id' t).mul_const g)
  have hs : ∀ F : ℝ→ℝ,rescale 1 F=F := fun F=>by funext x;simp [rescale]
  simpa only [weightAt,hs,Function.comp_def,one_mul,mul_comm g] using hh

theorem physical_slide_cont {H : ℝ→ℝ} (hc : ContDiff ℝ ∞ H) (X T : ℕ) (g : ℝ) :
    Continuous (fun t=>sieve (Real.log X) (slide H (t*g)) T) :=
  continuous_iff_continuousAt.mpr fun t=>(physical_slide_deriv hc X T g t).continuousAt

theorem drift_point {H : ℝ→ℝ} (hc : ContDiff ℝ ∞ H)
    (X T : ℕ) {a g : ℝ} (hg : 0<g) (ha : 0≤a) (ha' : a≤g) :
    |sieve (Real.log X) (slide H a) T|≤|sieve (Real.log X) H T|+
      g*(∫ t in (0:ℝ)..1,|sieve (Real.log X) (slide (deriv H) (t*g)) T|) := by
  let F := fun t=>sieve (Real.log X) (slide H (t*g)) T
  let G := fun t=>sieve (Real.log X) (slide (deriv H) (t*g)) T
  have hb : 0≤a/g := div_nonneg ha hg.le
  have hb' : a/g≤1 := (div_le_one hg).mpr ha'
  have hG := physical_slide_cont (contDiff_infty_iff_deriv.mp hc).2 X T g
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _=>physical_slide_deriv hc X T g t) ((continuous_const.mul hG).intervalIntegrable (μ:=volume) 0 (a/g))
  change (∫ t in (0:ℝ)..a/g,g*G t)=F (a/g)-F 0 at he
  have hF1 : F (a/g)=sieve (Real.log X) (slide H a) T := by unfold F;rw [div_mul_cancel₀ _ hg.ne']
  have hF0 : F 0=sieve (Real.log X) H T := by unfold F;rw [zero_mul,show slide H 0=H by funext x;simp[slide]]
  rw [hF1,hF0] at he
  have hi := (intervalIntegral.abs_integral_le_integral_abs
    (μ:=volume) (f:=fun t=>g*G t) hb).trans
      (intervalIntegral.integral_mono_interval le_rfl hb hb'
      (Eventually.of_forall fun _=>abs_nonneg _) ((continuous_const.mul hG).abs.intervalIntegrable (μ:=volume) 0 1))
  simp_rw [abs_mul,abs_of_pos hg] at hi
  rw [he,intervalIntegral.integral_const_mul] at hi
  exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans hi)

theorem slide_cost7 {B : ℝ} {H : ℝ→ℝ} (hc : SmoothCost 8 B H) {t : ℝ} (ht : 0≤t) :
    SmoothCost 7 B (slide (deriv H) t) := slide_cost hc.down ht

theorem energy_bound_smooth {B : ℝ} {H : ℝ→ℝ} (hc : SmoothCost 7 B H) :
    energy497 H≤B^2 ∧ cumulative (deriv (deriv H)) 1≤B^2 := by
  have h (F : ℝ→ℝ) (hc : SmoothCost 5 B F) : (∫ x in (0:ℝ)..1,(F x)^2)≤B^2 := by
    calc
      _ ≤ ∫ x in (0:ℝ)..1,B^2 := intervalIntegral.integral_mono_on zero_le_one
        (hc.cont.pow 2 |>.intervalIntegrable (μ:=volume) _ _) (continuous_const.intervalIntegrable _ _)
        (fun x hx=>by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc.bound _ hx.1) _)
      _ = _ := by simp
  exact ⟨h _ hc.down.shorten,h _ hc.down.down⟩

#print axioms drift_point
#print axioms slide_cost7
end EHReflect.Arithmetic.DirectMark224
