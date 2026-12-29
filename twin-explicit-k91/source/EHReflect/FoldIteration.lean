import EHReflect.FoldCharge

/-! Only a logarithmic number of steps is needed for resolution b. There is no count of microscopic cuts. -/
noncomputable section
namespace EHReflect.Moments.Fold
open MeasureTheory Set Filter Topology Balanced

variable {b s C D d : ℝ} {f : Parts → ℝ} {z : Parts}

theorem iterate (h : Flat f b C D s z) (hf : AllTests f) (ht : TailSym f) (hC : 0 ≤ C)
    (hd : 0 ≤ d) (hs : d ≤ s) (n : ℕ) :
    |parent f s z d| ≤ 4*n*D + (2*C*(3/4)^n)*s := by
  induction n generalizing s z d with
  | zero => simpa using initial h hf hC hd hs
  | succ n ih =>
    have h₁ := linearBound (A:=4*n*D) (B:=2*C*(3/4)^n) h hf hd hs
      (fun _ _ hh hl => ih hh hd hl)
    have h₂ := linearBound (A:=4*n*D) (B:=2*C*(3/4)^n) h hf
      (sub_nonneg.mpr hs) (sub_le_self _ hd) (fun _ _ hh hl => ih hh (sub_nonneg.mpr hs) hl)
    apply le_of_mul_le_mul_left _ h.base.pos
    have hx := (recurrence h hf ht hd hs).trans
      (add_le_add (add_le_add (le_refl _) h₁) h₂)
    refine (hx.trans (merge (by positivity) D s d)).trans_eq ?_
    rw [pow_succ,Nat.cast_succ]
    ring

theorem geometric (n : ℕ) (hn : 1 ≤ 2^n*b) : (3/4:ℝ)^(3*n) ≤ b := by
  rw [pow_mul]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (3/4)^3)
    (by norm_num : (3/4:ℝ)^3 ≤ 1/2) n
  rw [show (1/2:ℝ)^n = 1/2^n by rw [div_pow,one_pow]] at h
  exact h.trans ((div_le_iff₀ (by positivity)).mpr (by rw [mul_comm];exact hn))

theorem resolved (h : Flat f b C D s z) (hf : AllTests f) (ht : TailSym f) (hC : 0 ≤ C)
    (hd : 0 ≤ d) (hs : d ≤ s) {n : ℕ} (hn : 1 ≤ 2^n*b) :
    |parent f s z d| ≤ (12*n+2)*D := by
  have h₁ := (mul_le_of_le_one_right (by positivity : 0 ≤ 2*C*(3/4:ℝ)^(3*n))
    h.base.le).trans (mul_le_mul_of_nonneg_left (geometric _ hn) (by positivity))
  have h₂ := iterate h hf ht hC hd hs (3*n)
  push_cast at h₂
  linarith only [h₁,h₂,h.large]

theorem window (h : Flat f b C D s z) (hf : AllTests f) (ht : TailSym f) (hC : 0 ≤ C)
    (hd : 0 ≤ d) (hs : 2*d ≤ s) {n : ℕ} (hn : 1 ≤ 2^n*b) :
    |∫ x in d..2*d, skew f s z x| ≤ 2*(12*n+2)*D := by
  have hx := resolved h hf ht hC hd (by linarith only [hd,hs]) hn
  have hy := resolved h hf ht hC (by positivity : 0 ≤ 2*d) hs hn
  have hz := skewInt hf h.base.box h.base.le (le_refl 0) h.base.pos.le
  have hu := intervalIntegral.integral_add_adjacent_intervals
    (restrict_start hz hd (by linarith only [hd] : d ≤ 2*d) hs)
    (restrict_start hz (by positivity) hs le_rfl)
  change _ + parent f s z (2*d) = parent f s z d at hu
  rw [eq_sub_of_add_eq hu]
  exact (abs_sub _ _).trans (by linarith only [hx,hy])

#print axioms iterate
#print axioms geometric
#print axioms resolved
#print axioms window
end EHReflect.Moments.Fold
