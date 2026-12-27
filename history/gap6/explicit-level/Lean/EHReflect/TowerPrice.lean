import EHReflect.TowerRates

/-! Fourth-moment cost and the explicit decay of the error charge. -/
noncomputable section
namespace EHReflect.Resolution.Tower
open Path Arithmetic Limit Short

variable {x H : ℝ} {a b : ℤ}

theorem Up.start (u : Up 2 x a) : Up 2 (startCost x) (80+4*a) := by
  have v := (up2 144 8 (by norm_num) (by norm_num)).mul (u.pow 4)
  exact (v.mul ((up2 16 4 (by norm_num) (by norm_num)).pow 18)).raise (by omega)

theorem Up.run (u : Up 2 x a) (k : ℕ) :
    Up 2 (fourthRun x k) (80+4*a+7*k) := by
  induction k with
  | zero => exact ((up2 144 8 (by norm_num) (by norm_num)).mul (u.pow 4)).raise (by omega)
  | succ k ih =>
    exact (u.start.add ((up2 36 6 (by norm_num) (by norm_num)).mul ih)).raise (by omega)

theorem Up.fourth (u : Up 2 x a) : Up 2 (fourthPrice x) (120+4*a) := by
  have v := u.start.add ((up2 18 5 (by norm_num) (by norm_num)).mul (u.run 4))
  have h := up2 8 3 (by norm_num) (by norm_num)
  have w := ((up2 (9/8) 1 (by norm_num) (by norm_num)).mul v).add ((h.pow 4).mul u.start)
  exact (h.mul w).raise (by omega)

theorem upH (k : ℕ) : Up 2 (fourthPrice (approxPrice k)) (10500+24*k) :=
  (upApprox k).fourth.raise (by omega)

theorem upFee (hH : Up 2 H b) :
    Up 2 (fee (200*numericRates.A) gainPrice H) (max 6200 (6058+b)) := by
  have h := up2 200 8 (by norm_num) (by norm_num)
  have hp := h.mul upA
  have v := hp.mul h
  have f := up2 4 2 (by norm_num) (by norm_num)
  have d := up2 16 4 (by norm_num) (by norm_num)
  have c := up2 (3/4) 0 (by norm_num) (by norm_num)
  have p := (((((v.mul d).mul upM).mul (c.pow 2)).abs.mul f).div
    ((down2 16 4 (by norm_num)).pow 2))
  have q : Up 2 (Four.secondK (200*numericRates.A) gainPrice) 6200 :=
    ((v.mul (up2 48 6 (by norm_num) (by norm_num))).mul (upM.pow 2)).raise (by decide)
  have r := (v.mul (up2 (5/4) 1 (by norm_num) (by norm_num))).abs.mul f
  exact ((upOne (le_refl (2:ℝ))).peak ((p.peak q).peak (r.peak (hp.mul hH)))).raise (by omega)

theorem pay128 (hH : Up 2 H b) (a : ℕ) (h₁ : 6227 ≤ a) (h₂ : 6085+b ≤ a) :
    Four.charge (200*numericRates.A) gainPrice H (128*a) ≤ 1/8 := by
  have hu : Up 2 (1-Four.rho)⁻¹ 8 :=
    up2 _ 8 (inv_nonneg.mpr (sub_pos.mpr Four.rho_lt).le) (rho_const.trans (by norm_num))
  have hp : Up 2 (Four.price (200*numericRates.A) gainPrice H) (max 6200 (6058+b)) :=
    ⟨le_rfl,zero_le_one.trans (le_max_left _ _),(fee_bound _ _ _).trans (upFee hH).hi⟩
  rw [Four.charge,← Four.dy_rho]
  exact (((hp.mul (hu.mul hu)).mul (upDy a)).mul hu).eighth (by omega)

#print axioms upH
#print axioms pay128

end EHReflect.Resolution.Tower
