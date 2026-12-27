import EHReflect.PowerProfile
import EHReflect.SingleTotal

/-! Complementary divisors for a cutoff at the ideal residual y,
including the exact shift between y and the true residual. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit

theorem shifted_completion (l : Parts) (j : ℕ) (y : ℝ) {h : ℝ} (hh : 0 < h) :
    Q (complete j y) l - Q (shortPower j y h) l =
      (-1:ℝ)^l.length * (h^j * Q (rescale (2*h)
        (slide (reversePower j) ((y-l.sum)/(2*h)))) l) := by
  let F := rescale (2*h) (slide (reversePower j) ((y-l.sum)/(2*h)))
  have he : (fun v => complete j y v - shortPower j y h v) =
      (fun v => h^j * F (l.sum-v)) := by
    funext v
    have hp : 2*((l.sum-v)/(2*h)+(y-l.sum)/(2*h)) = (y-v)/h := by
      field_simp
      ring
    simp only [shortPower,shortPart,complete,F,rescale,slide,reversePower,hp]
    rw [div_pow,← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero j hh.ne')]
    ring
  have hh' := diff_sub l (complete j y) (shortPower j y h) 0
  rw [he,diff_mul] at hh'
  change h^j * Q (fun v => F (l.sum-v)) l =
    Q (complete j y) l - Q (shortPower j y h) l at hh'
  rw [Q_reflect] at hh'
  exact hh'.symm.trans (mul_left_comm _ _ _)

theorem shifted_abs (X j : ℕ) {T : ℕ} (ht : Squarefree T) (y : ℝ)
    {h : ℝ} (hh : 0 < h) :
    |sieve (Real.log X) (complete j y) T - sieve (Real.log X) (shortPower j y h) T| =
      h^j * |weightAt X (2*h)
        (slide (reversePower j) ((y-part (Real.log X) T)/(2*h))) T| := by
  rw [sieve,sieve,shifted_completion _ _ _ hh,parts_sum _ ht,abs_mul,abs_pow,abs_neg,
    abs_one,one_pow,one_mul,abs_mul,abs_of_nonneg (pow_nonneg hh.le _)]
  rfl

#print axioms shifted_abs
end EHReflect.Arithmetic
