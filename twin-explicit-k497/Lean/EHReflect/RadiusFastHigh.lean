import EHReflect.SharpHigh
noncomputable section
namespace EHReflect.Resolution.Radius
open Four Tilt Tower Path Mirror
variable {ρ : ℝ} {L r : ℕ}
theorem fastHighNumeric (h : Down 2 ρ (-L)) (hr : 9*L+35 ≤ r) :
    priceHigh Sharp.allowance ρ r ≤ 1/256 := by
  have hA := up2 Sharp.allowance 5 Sharp.allowNN (by norm_num [Sharp.allowance])
  have hb := h.div (up2 400 9 (by norm_num) (by norm_num)) (by norm_num)
  have hu := h.div (upBase le_rfl) (by norm_num)
  have hv := ((upOne (le_refl (2:ℝ))).div hu).pow 8
  have hc := (up2 8 3 (by norm_num) (by norm_num)).mul hv
  have hh : Up 2 (Tilt.total Sharp.allowance ρ (ρ/400) 8) (9*(L:ℤ)+27) := by
    unfold Tilt.total
    rw [Nat.cast_ofNat]
    exact (((hA.div hb).mul hc).add (upOne le_rfl)).raise (by omega)
  exact (((upDy r).mul hh).raise (by omega : -(r:ℤ)+(9*L+27) ≤ -8)).hi.trans (by norm_num)


#print axioms fastHighNumeric
end EHReflect.Resolution.Radius
