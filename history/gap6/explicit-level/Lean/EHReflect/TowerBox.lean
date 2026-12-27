import EHReflect.TowerRoom

/-! All non-dyadic costs are bounded by one common natural carrier. -/
noncomputable section
namespace EHReflect.Resolution.Tower
open Path Arithmetic Limit Short

open Moments
variable {ρ x : ℝ} {L z : ℕ} {a : ℤ}

structure Box (z : ℕ) (ρ : ℝ) : Prop where
  size : 1024 ≤ z
  small : ρ < 1
  rough : Down z ρ (-1)
  space : Down z (room ρ) (-1)
  rank : Up z (maxRank ρ : ℝ) 1
  rate : Up z numericRates.A 1
  square : Up z (sqConst (transitionPrice 5)) 1
  shield : Up z shieldPrice 1
  even : Up z (evenCost numericRates.A ρ) 1
  odd : Up z (oddCost numericRates.A) 1

theorem upBudget : Up 2 (Completion.budget numericRates.A) 6073 :=
  ((up2 5760000 23 (by norm_num) (by norm_num)).mul upA).raise (by decide)

theorem upOdd : Up 2 (oddCost numericRates.A) 6090 := by
  have h := (up2 16 4 (by norm_num) (by norm_num)).mul ((up2 6 3 (by norm_num) (by norm_num)).pow 4)
  exact (h.mul upBudget).raise (by decide)

theorem upEven (h : Down 2 ρ (-L)) :
    Up 2 (evenCost numericRates.A ρ) (6100+4*L) := by
  have r := ((upBase (le_refl (2:ℝ))).mul (upRank h)).pow 4
  have s := ((up2 16 4 (by norm_num) (by norm_num)).mul r).add
    (up2 2500 12 (by norm_num) (by norm_num))
  exact (s.mul upBudget).raise (by omega)

theorem carrierCast (L : ℕ) : (carrier L:ℝ) = 2^depth L := by
  rw [carrier]
  norm_cast

theorem carrierSize (h : 6050 ≤ L) : 1024 ≤ carrier L := by
  have h' := depthGe L
  exact le_trans (by decide : 1024 ≤ (2:ℕ)^10)
    (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega : 10 ≤ depth L))

theorem carrierBase (h : 6050 ≤ L) : (2:ℝ) ≤ carrier L := by
  exact_mod_cast le_trans (by decide : 2 ≤ 1024) (carrierSize h)

theorem Up.carrierBound (u : Up 2 x a) (h : 6050 ≤ L) (ha : a ≤ depth L) :
    Up (carrier L) x 1 := by
  apply upConst (carrierBase h) u.nn
  rw [carrierCast,← zpow_natCast]
  exact (u.raise ha).hi

theorem Down.carrierBound (u : Down 2 x a) (h : 6050 ≤ L) (ha : -(depth L:ℤ) ≤ a) :
    Down (carrier L) x (-1) := by
  refine ⟨carrierBase h,?_⟩
  rw [carrierCast,zpow_neg,zpow_one,← zpow_natCast,← zpow_neg]
  exact (u.lower ha).lo

theorem boxOf (hL : 6050 ≤ L) (h : Down 2 ρ (-L)) (h' : ρ < 1) :
    Box (carrier L) ρ := by
  have hD := depthGe L
  exact ⟨carrierSize hL,h',h.carrierBound hL (by omega),
    (downRoom hL h).carrierBound hL le_rfl,(upRank h).carrierBound hL (by omega),
    upA.carrierBound hL (by omega),upT5.squareCost.carrierBound hL (by omega),
    upShield.carrierBound hL (by omega),(upEven h).carrierBound hL (by omega),
    upOdd.carrierBound hL (by omega)⟩

theorem Front.box {j k J : ℕ} (h : Front j k J L) :
    Box (carrier L) (gap j k J) :=
  boxOf h.scale (downGap h.order h.space) (gap_range _ _ _).2

#print axioms Front.box

end EHReflect.Resolution.Tower
