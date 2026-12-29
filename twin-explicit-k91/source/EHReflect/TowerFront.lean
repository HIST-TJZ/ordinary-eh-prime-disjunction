import EHReflect.TowerPrice

/-! Explicit first, second, and boundary cutoffs. The first two are multiples of 128. -/
noncomputable section
namespace EHReflect.Resolution.Tower
open Path Arithmetic Limit Short

variable {j k J L i : ℕ}

theorem downEdge (h : k ≤ j) : Down 2 (edge j k) (-j-7) := by
  have he : Down 2 (min (Four.width j) (Four.width k)) (-j-4) :=
    ⟨le_rfl,le_min (downWidth j).lo ((downWidth k).lower (by omega : -(j:ℤ)-4 ≤ -k-4)).lo⟩
  exact (he.div (up2 5 3 (by norm_num) (by norm_num)) (by norm_num)).lower (by omega)

theorem downGap (h : k ≤ j) (hL : j+2*J+9 ≤ L) :
    Down 2 (gap j k J) (-L) := by
  have u := (downEdge h).mul ((downDy J).pow 2)
  exact (u.div (up2 4 2 (by norm_num) (by norm_num)) (by norm_num)).lower (by omega)

theorem upPair (h : k ≤ j) (hi : i ≤ j) :
    Up 2 (pairBudget (approxPrice i) shieldPrice (edge j k)) (6030+13*j) := by
  have u := (up2 3 2 (by norm_num) (by norm_num)).mul (upApprox i).squareCost
  have v := ((up2 4 2 (by norm_num) (by norm_num)).mul upShield).div (downEdge h)
  exact (((upBase (le_refl (2:ℝ))).mul (u.mul v)).add ((upApprox i).pow 2)).raise (by omega)

theorem tailPaid (h : k ≤ j) (hJ : 6040+13*j ≤ J) :
    8*Four.dy J*numericRates.pairCost j k ≤ 1/8 := by
  have u := (upPair h (le_refl j)).add (upPair h h)
  exact (((up2 8 3 (by norm_num) (by norm_num)).mul (upDy J)).mul u).eighth (by omega)

structure Front (j k J L : ℕ) : Prop where
  scale : 6050 ≤ L
  order : k ≤ j
  first : ∃ a : ℕ, j = 128*a ∧ 16585+24*k ≤ a
  second : ∃ a : ℕ, k = 128*a ∧ 6227 ≤ a
  boundary : 6040+13*j ≤ J
  space : j+2*J+9 ≤ L

theorem Front.payFirst (h : Front j k J L) :
    Four.charge (200*numericRates.A) gainPrice (fourthPrice (approxPrice k)) j ≤ 1/8 := by
  obtain ⟨a,rfl,ha⟩ := h.first
  exact pay128 (upH k) a (by omega) (by omega)

theorem Front.paySecond (h : Front j k J L) :
    Four.charge (200*numericRates.A) gainPrice 1 k ≤ 1/8 := by
  obtain ⟨a,rfl,ha⟩ := h.second
  exact pay128 (upOne le_rfl) a ha (by omega)

theorem frontExample : Front 2519142400 819200 32748857700 (2^36) := by
  exact ⟨by decide,by decide,⟨19680800,by decide,by decide⟩,
    ⟨6400,by decide,by decide⟩,by decide,by decide⟩

#print axioms tailPaid
#print axioms Front.payFirst
#print axioms frontExample

end EHReflect.Resolution.Tower
