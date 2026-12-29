import EHReflect.ShortPrice

/-! A variable translation spends only the length of its actual interval. -/
noncomputable section
namespace EHReflect.Resolution.ShortShift
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Four
open scoped ContDiff

open Moments SizedLimit 

variable {F : ℝ → ℝ} {a e : ℝ}

theorem localized_variation (hc : ContDiff ℝ ∞ F) (X T : ℕ) (s : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ e) (he' : 0 < e) :
    |weightAt X s (slide F a) T| ≤ |weightAt X s F T| +
      e * ∫ u in (0:ℝ)..1, |weightAt X s (slide (deriv F) (e*u)) T| := by
  have ht' := intervalIntegral.integral_comp_mul_left (a:=(0:ℝ)) (b:=1)
    (fun t => |weightAt X s (slide (deriv F) t) T|) he'.ne'
  simp only [mul_zero,mul_one,smul_eq_mul] at ht'
  rw [ht',mul_inv_cancel_left₀ he'.ne']
  obtain ⟨hd,hg⟩ := contDiff_infty_iff_deriv.mp hc
  have ht := slide_cont hg X T s
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => slide_weight (F:=F) (G:=deriv F)
      (fun x => (hd x).hasDerivAt) X T s t) (ht.intervalIntegrable 0 a)
  rw [show slide F 0 = F by funext x; simp [slide]] at he
  have hi := (intervalIntegral.abs_integral_le_integral_abs
    (μ:=volume) (f:=fun t => weightAt X s (slide (deriv F) t) T) ha).trans
      (intervalIntegral.integral_mono_interval le_rfl ha ha'
        (Eventually.of_forall fun _ => abs_nonneg _) (ht.abs.intervalIntegrable 0 e))
  rw [he] at hi
  exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans hi)


variable {o : Mode} {X k : ℕ} {δ b r D B : ℝ} {f : Parts → ℝ}

theorem relative (h : AbsRoom o X k δ b r D f)
    (hc : ContDiff ℝ ∞ F)
    (hd : ∀ t : ℝ, 0 ≤ t → ShortProfile B r r (slide (deriv F) t))
    (he : 0 < e) :
    o.charge X k (fun x T Z => ∫ t in (0:ℝ)..1,
      absolutePay X r b f (slide (deriv F) (e*t)) x T Z) ≤
        2 * envelopeCost o X k δ b r D B Leibniz.shieldCost f := by
  have hg := (contDiff_infty_iff_deriv.mp hc).2
  have hi := o.charge_integral X k (F:=fun t => absolutePay X r b f (slide (deriv F) (e*t)))
    (fun x T Z => continuous_const.mul
      (((slide_cont hg X T r).comp (continuous_const.mul continuous_id')).abs.mul continuous_const))
  exact hi.bound fun t ht _ => h.absolute Leibniz.shieldBound (hd _ (mul_nonneg he.le ht))

#print axioms localized_variation
#print axioms relative

end EHReflect.Resolution.ShortShift
