import EHReflect.ThinNet

/-! Absolute exponent bookkeeping for the fourth-moment cutoff and the remaining tail. -/
noncomputable section
namespace EHReflect.Resolution.Thin
open Short Finset Arithmetic Limit Path Tower Tilt Weighted Separate Leibniz ShortShift

variable {u p : ℕ}

theorem high_total (u : ℕ) :
    Up 2 (Tilt.total prices.A (Four.dy u) (Weighted.sieve u) 32) (80+33*(u:ℤ)) := by
  have ha := ShortShift.rate.div (sieveLo u)
  have hd := (downDy u).div (up2 2 1 (by norm_num) (by norm_num)) (by norm_num)
  have hv := up2 (32:ℕ) 5 (by norm_num) (by norm_num)
  exact ((ha.mul (hv.mul (((upOne le_rfl).div hd).pow 32))).add (upOne le_rfl)).raise
    (by norm_num only [Nat.cast_ofNat];omega)

theorem tail_paid (hu : u ≤ 3072) :
    Four.dy cutoff * Tilt.total prices.A (Four.dy u) (Weighted.sieve u) 32 ≤ 1 := by
  exact ((upDy cutoff).mul (high_total u)).leOne (by unfold cutoff;omega)

theorem fourth_bound (m : ℕ) : Up 2 (fourth (width (2^m))) (322+64*(m:ℤ)) := by
  have hx : Up 2 reserve 57 := (up2Pow 57).raise (by decide)
  have hy := hx.div (downDy 24)
  have hz := (Leibniz.upPeak up5).mul ((upOne le_rfl).div (deep m))
  exact ((hy.mul hz).add (upBase le_rfl)).raise (by omega)

theorem threshold (u : ℕ) : Four.dy (u+9) ≤ Weighted.sieve u :=
  (upDy (u+9)).le (sieveLo u) (by omega)

theorem minimum_scope (hp : 1 ≤ p) : rad (posIndex p) ≤ scope := by
  rw [indexWidth]
  exact (wide p).le (downDy 24) (by omega)

#print axioms high_total
#print axioms tail_paid
#print axioms fourth_bound
#print axioms threshold
#print axioms minimum_scope

end EHReflect.Resolution.Thin
