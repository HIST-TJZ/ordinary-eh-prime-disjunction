import EHReflect.SizedGuard

/-! The terminal estimate depends only on the two retained-column bounds and the order-two gain. -/
noncomputable section
namespace EHReflect.Resolution.SizedLimit
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Tower
variable {H : ℝ} {b : ℤ}

theorem upAllowance : Up 2 allowance 70 := up2Pow 70

theorem upFee (hH : Up 2 H b) :
    Up 2 (fee (200*allowance) gainPrice H) (max 204 (78+b)) := by
  have h := up2 200 8 (by norm_num) (by norm_num)
  have hp := h.mul upAllowance
  have v := hp.mul h
  have f := up2 4 2 (by norm_num) (by norm_num)
  have d := up2 16 4 (by norm_num) (by norm_num)
  have c := up2 (3/4) 0 (by norm_num) (by norm_num)
  have p := (((((v.mul d).mul upM).mul (c.pow 2)).abs.mul f).div
    ((down2 16 4 (by norm_num)).pow 2))
  have q : Up 2 (Four.secondK (200*allowance) gainPrice) 204 :=
    ((v.mul (up2 48 6 (by norm_num) (by norm_num))).mul (upM.pow 2)).raise (by decide)
  have r := (v.mul (up2 (5/4) 1 (by norm_num) (by norm_num))).abs.mul f
  exact ((upOne (le_refl (2:ℝ))).peak ((p.peak q).peak (r.peak (hp.mul hH)))).raise (by omega)

theorem pay128 (hH : Up 2 H b) (a : ℕ) (h₁ : 231 ≤ a) (h₂ : 105+b ≤ a) :
    Four.charge (200*allowance) gainPrice H (128*a) ≤ 1/8 := by
  have hu : Up 2 (1-Four.rho)⁻¹ 8 :=
    up2 _ 8 (inv_nonneg.mpr (sub_pos.mpr Four.rho_lt).le) (rho_const.trans (by norm_num))
  have hp : Up 2 (Four.price (200*allowance) gainPrice H) (max 204 (78+b)) :=
    ⟨le_rfl,zero_le_one.trans (le_max_left _ _),(fee_bound _ _ _).trans (upFee hH).hi⟩
  rw [Four.charge,← Four.dy_rho]
  exact (((hp.mul (hu.mul hu)).mul (upDy a)).mul hu).eighth (by omega)

theorem singletonCharge {a k : ℕ} (hk : k = 128*a) (ha : 231 ≤ a) :
    Four.charge (200*allowance) gainPrice 1 k ≤ 1/8 := by
  rw [hk]
  exact pay128 (upOne le_rfl) a ha (by omega)

#print axioms upFee
#print axioms pay128
#print axioms singletonCharge

end EHReflect.Resolution.SizedLimit
