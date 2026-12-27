import EHReflect.BetaSlope
import EHReflect.FractionBands

/-! Identify the exact dyadic window and sum the coarse and marked estimates at their common scale. -/
noncomputable section
namespace EHReflect.Resolution.Beta
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

theorem width_eq {n k : ℕ} (hk : k = 4*n) : Four.width k = Fractional.radius (dy n) := by
  rw [Four.width,Fractional.radius,dy,dy,hk,Nat.mul_comm 4 n,pow_mul]

theorem power_eq {n k : ℕ} (hk : k = 4*n) (i : ℕ) :
    (dy n)^6 * (dy i)^2 = rho^(192*k+256*i) := by
  rw [dy_rho,dy_rho,← pow_mul,← pow_mul,← pow_add,hk]
  congr 1
  omega

theorem fineScale {k m : ℕ} (hm : k+9 ≤ m) :
    dy m = dy k/512*dy (m-(k+9)) := by
  have hh := Nat.add_sub_of_le hm
  calc
    dy m = dy ((k+9)+(m-(k+9))) := by rw [hh]
    _ = _ := by unfold dy;rw [pow_add,pow_add];norm_num;ring

theorem fineSmall {k m : ℕ} (hm : k+9 ≤ m) : dy m ≤ Four.width k := by
  rw [fineScale hm,Four.width]
  have h := dy_pos k
  linarith only [h,mul_le_of_le_one_right h.le (dy_le (m-(k+9)))]

theorem fineCost {k m : ℕ} (hm : k+9 ≤ m) :
    Sharp.second k*dy m ≤ 5*dy (m-(k+9)) := by
  have hd := dy_pos k
  have hs := dy_pos (m-(k+9))
  rw [fineScale hm,Sharp.second,Four.width]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_pos hd hs]

theorem realCost {n k : ℕ} (hk : k = 4*n) (m l : ℕ) :
    Fractional.price l (low m) (dy m) (bump k) ≤
      36000 * rho^(192*k+256*(m-(k+9))) := by
  have hz := slopeZero k
  rw [width_eq hk] at hz
  rcases le_total m (k+9) with hm|hm
  · have hu := Fractional.priceAll (v:=dy m) (low_pos m) (dy_pos n) (by norm_num)
      (bumpTest k) (bumpDeriv k) (slopeCont k) (slopeBound k) hz l
    refine hu.trans_eq ?_
    rw [← power_eq hk,Nat.sub_eq_zero_of_le hm]
    norm_num [dy]
    ring
  have hv := fineSmall hm
  have hv' := hv.trans_lt ((Four.width_le k).trans_lt (by norm_num : (1:ℝ)/16 < 1))
  rw [width_eq hk] at hv
  have hM : 0 ≤ Sharp.second k := by have := Four.width_pos k;unfold Sharp.second;positivity
  have hu := Fractional.priceSmall (low_pos m) (low_dy m) hv' hv (dy_pos n) hM
    (bumpTest k) (bumpDeriv k) (slopeCont k) (slopeChange k) hz l
  refine hu.trans ?_
  rw [← power_eq hk,mul_assoc (1440*_) _ _,← mul_pow]
  have h₁ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hM (dy_pos m).le) (fineCost hm) 2)
    (by positivity : 0 ≤ 1440*(dy n)^6)
  exact h₁.trans_eq (by ring)

#print axioms width_eq
#print axioms power_eq
#print axioms fineScale
#print axioms fineSmall
#print axioms fineCost
#print axioms realCost

end EHReflect.Resolution.Beta
