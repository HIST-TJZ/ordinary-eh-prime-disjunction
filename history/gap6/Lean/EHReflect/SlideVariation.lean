import EHReflect.PowerProfile
import EHReflect.BoostRead

/-! An integer-dependent shift can be bounded by a fixed value and
a unit interval integral of the absolute derivative. The absolute
value stays inside the integral. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Filter Topology MeasureTheory
open scoped ContDiff

variable {F G : ℝ → ℝ} {a : ℝ}

theorem slide_diff (hd : ∀ t, HasDerivAt F (G t) t) (s : ℝ) (l : Parts) (x t : ℝ) :
    HasDerivAt (fun u => diff l (rescale s (slide F u)) x)
      (diff l (rescale s (slide G t)) x) t := by
  induction l generalizing x with
  | nil =>
    have hh := (hd (x/s+t)).comp t ((hasDerivAt_id' t).const_add (x/s))
    simpa only [diff_nil,rescale,slide,mul_one,Function.comp_def] using hh
  | cons z l ih =>
    simp only [diff_cons]
    exact (ih x).sub (ih (x+z))

theorem slide_weight (hd : ∀ t, HasDerivAt F (G t) t) (X T : ℕ) (s t : ℝ) :
    HasDerivAt (fun u => weightAt X s (slide F u) T)
      (weightAt X s (slide G t) T) t :=
  slide_diff hd _ _ _ _

theorem slide_cont (hc : ContDiff ℝ ∞ F) (X T : ℕ) (s : ℝ) :
    Continuous fun u => weightAt X s (slide F u) T := by
  have hd := (contDiff_infty_iff_deriv.mp hc).1
  exact continuous_iff_continuousAt.mpr fun t =>
    (slide_weight (G:=deriv F) (fun x => (hd x).hasDerivAt) X T s t).continuousAt

theorem slide_variation (hc : ContDiff ℝ ∞ F) (X T : ℕ) (s : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    |weightAt X s (slide F a) T| ≤ |weightAt X s F T| +
      ∫ u in (0:ℝ)..1, |weightAt X s (slide (deriv F) u) T| := by
  obtain ⟨hd,hg⟩ := contDiff_infty_iff_deriv.mp hc
  have ht := slide_cont hg X T s
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => slide_weight (F:=F) (G:=deriv F)
      (fun x => (hd x).hasDerivAt) X T s t) (ht.intervalIntegrable 0 a)
  rw [show slide F 0 = F by funext x; simp [slide]] at he
  have hi := (intervalIntegral.abs_integral_le_integral_abs
    (μ:=volume) (f:=fun t => weightAt X s (slide (deriv F) t) T) ha).trans
      (intervalIntegral.integral_mono_interval le_rfl ha ha'
        (Eventually.of_forall fun _ => abs_nonneg _) (ht.abs.intervalIntegrable 0 1))
  rw [he] at hi
  exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans hi)

#print axioms slide_variation
end EHReflect.Arithmetic
