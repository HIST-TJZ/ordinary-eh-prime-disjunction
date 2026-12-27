import EHReflect.TowerBulk

/-! The secondary sieve suppresses the exponential rank majorant, with fixed powers to spare. -/
noncomputable section
namespace EHReflect.Resolution.Tower
open Path Arithmetic Limit Short

variable {z : ℕ} {ρ x : ℝ}

def micro (z : ℕ) : ℕ := 2^(8*z^660)
def needle (z : ℕ) := rad (z^660)
def thread (z : ℕ) := rad (z^250)
def stepIndex (z : ℕ) := (micro z)^64

theorem microGe (hz : 2 ≤ z) : 2 ≤ micro z := by
  have h : 0 < z := by omega
  exact (pow_one (2:ℕ)).symm.le.trans (pow_le_pow_right₀ (by decide)
    (show 1 ≤ 8*z^660 from Nat.one_le_iff_ne_zero.mpr (by positivity)))

theorem stepGe (hz : 2 ≤ z) : 64 ≤ stepIndex z :=
  le_trans (by decide : 64 ≤ (2:ℕ)^64)
    (pow_le_pow_left₀ (Nat.zero_le _) (microGe hz) 64)

theorem stepWidth (z : ℕ) : rad (stepIndex z) = width (micro z) := by
  simp only [rad,stepIndex,width,Nat.cast_pow,one_div,inv_pow]

theorem needleCeil (z : ℕ) : ⌈2/needle z⌉₊ = 2*z^660 := by
  have e : 2/needle z = ((2*z^660:ℕ):ℝ) := by
    rw [needle,rad,one_div,div_inv_eq_mul]
    norm_cast
  rw [e,Nat.ceil_natCast]

theorem upCoarse (z : ℕ) : Up 2 (coarse (needle z)) (4*(z^660:ℕ)) := by
  rw [coarse,needleCeil]
  exact ((up2Pow (2*z^660)).pow 2).raise (by omega)

theorem upMicro (z : ℕ) : Up 2 (rad (micro z)) (-(8*(z^660:ℕ):ℤ)) := by
  rw [rad,micro,one_div,Nat.cast_pow,Nat.cast_ofNat]
  exact (down2Pow (8*z^660)).inv.raise (by omega)

theorem Box.changeBase (h : Box z ρ) (hx : Up 2 x (-(4*(z^660:ℕ):ℤ))) :
    Up z x (-1000) := by
  have hu : (z:ℝ) ≤ 2^z := by exact_mod_cast (Nat.lt_two_pow_self (n:=z)).le
  have hv := (up2 _ z (by positivity) hu).pow 1000
  have hw : 1000*z ≤ z^660 :=
    (Nat.mul_le_mul_right z (by have := h.size; omega : 1000 ≤ z)).trans
      (by rw [← sq]; exact pow_le_pow_right₀ (by have := h.two; omega) (by decide))
  refine ⟨h.base,hx.nn,?_⟩
  have hh : (0:ℝ) < z := basePos h.base
  rw [zpow_neg,← show ((1000:ℕ):ℤ) = 1000 from rfl,zpow_natCast,
    ← one_div,le_div_iff₀ (by positivity)]
  exact (hx.mul hv).leOne (by omega)

theorem Box.tinyMicro (h : Box z ρ) : Up z (rad (micro z)) (-1000) :=
  h.changeBase ((upMicro z).raise (by omega))

theorem Box.coarseMicro (h : Box z ρ) :
    Up z (coarse (needle z)*rad (micro z)) (-1000) :=
  h.changeBase (((upCoarse z).mul (upMicro z)).raise (by omega))

theorem Box.lastWidth (h : Box z ρ) : width (micro z) ≤ needle z :=
  (rad_bounds (microGe h.two)).1.trans (h.tinyMicro.le (h.downRad 660) (by decide))

theorem Box.firstStep (h : Box z ρ) : rad (stepIndex z) ≤ width (bulk z) := by
  rw [stepWidth]
  exact (rad_bounds (microGe h.two)).1.trans (h.tinyMicro.le h.downWidth (by decide))

#print axioms Box.coarseMicro
#print axioms Box.firstStep

end EHReflect.Resolution.Tower
