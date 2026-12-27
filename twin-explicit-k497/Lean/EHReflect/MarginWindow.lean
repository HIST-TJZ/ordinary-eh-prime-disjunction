import EHReflect.MarginCompress

/-! A logarithmic cost in the ratio of the interval length to the error scale. -/
noncomputable section
namespace EHReflect.Resolution.Margin
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Tower Tilt
open scoped ContDiff

open Moments Moments.Balanced

variable {b s C D d : ℝ} {f : Parts → ℝ} {z : Parts}

theorem dyadic (hf : AllTests f) (ht : TailSym f)
    (hb : 0 < b) (hb' : b ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D) (k : ℕ) :
    Local f b C D (2^k*b) ((2+4*(k:ℝ))*D) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul,Nat.cast_zero,mul_zero,add_zero]
    intro s z d h hd hs hx
    exact begin_bound h hf hC hd hs hx
  | succ k ih =>
    have hx : b ≤ 2^k*b := le_mul_of_one_le_left hb.le (one_le_pow₀ (by norm_num))
    rw [pow_succ',mul_assoc,Nat.cast_succ,show (2+4*((k:ℝ)+1))*D=(2+4*k)*D+4*D by ring]
    intro s z d h hd hs hl
    exact advance hf ht ih hb hb' hC hD hx (by positivity) h hd hs hl

theorem local_window (h : Flat f b C D s z) (hf : AllTests f) (ht : TailSym f)
    (hb : 0 < b) (hb' : b ≤ 1) (hC : 0 ≤ C)
    (hd : 0 ≤ d) (hs : 2*d ≤ s) {k : ℕ} (hk : d ≤ 2^k*b) :
    |∫ x in d..2*d, Moments.skew f s z x| ≤ (8+8*(k:ℝ))*D := by
  have hD := (mul_nonneg hC hb.le).trans h.large
  have h₁ := dyadic hf ht hb hb' hC hD k h hd (by linarith only [hd,hs])
    ((min_le_left _ _).trans hk)
  have h₂ := dyadic hf ht hb hb' hC hD (k+1) h (by positivity : 0 ≤ 2*d) hs
    ((min_le_left _ _).trans (by rw [pow_succ',mul_assoc];exact mul_le_mul_of_nonneg_left hk (by norm_num)))
  have hz := Fold.skewInt hf h.base.box h.base.le (le_refl 0) h.base.pos.le
  have hu := intervalIntegral.integral_add_adjacent_intervals
    (restrict_start hz hd (by linarith only [hd] : d ≤ 2*d) hs)
    (restrict_start hz (by positivity) hs le_rfl)
  change _ + Fold.parent f s z (2*d) = Fold.parent f s z d at hu
  rw [eq_sub_of_add_eq hu]
  rw [Nat.cast_succ] at h₂
  exact (abs_sub _ _).trans (by linarith only [h₁,h₂])

#print axioms dyadic
#print axioms local_window

end EHReflect.Resolution.Margin
