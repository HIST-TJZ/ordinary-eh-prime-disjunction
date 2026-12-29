import EHReflect.K91ColumnNumbers
import EHReflect.K91TaperEnergy
import EHReflect.K91OneColumn
import EHReflect.K91BoundaryCoreMerged
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Limit Set Finset Filter Topology Moments
open DirectMark224

def polyMain91 (r : ℕ) (gamma : ℝ) (w : Pair) :=
  if (first w).length=r ∧ (1/2^15:ℝ)≤least (first w) ∧ (1/2^35:ℝ)≤least (last w)
  then gamma*(first w).prod*|Q broadMixed91 (last w)| else 0
def polyBoundaryX91 (r : ℕ) (gamma : ℝ) (w : Pair) :=
  gamma*rankBoundary91 r (1/2^15) true broadMixed91 (first w) (last w)
def polyBoundaryY91 (r : ℕ) (gamma : ℝ) (w : Pair) :=
  gamma*rankBoundary91 r (1/2^35) false broadMixed91 (first w) (last w)
def polyFull91 (r : ℕ) (gamma : ℝ) (w : Pair) :=
  if (first w).length=r then gamma*(first w).prod*|Q broadMixed91 (last w)| else 0
def focusEven91 (w : Pair) :=
  if (first w).length=1 ∧ localRho91≤least (last w) ∧ Even (last w).length
  then |Q broadG91 (last w)| else 0
def focusOdd91 (w : Pair) :=
  if (first w).length=1 ∧ localRho91≤least (last w) ∧ Odd (last w).length
  then |Q broadG91 (last w)| else 0
def focusH91 (w : Pair) :=
  if (first w).length=1 ∧ localRho91≤least (last w) then |Q broadH91 (last w)| else 0
def errShift91 (w : Pair) :=
  |diff (first w) symE91 (1-(first w).sum)-Q symE91 (first w)| * |Q broadMixed91 (last w)|

theorem polyFull_le91 (r : ℕ) {gamma : ℝ} (hg : 0≤gamma) (w : Pair) :
    polyFull91 r gamma w≤polyMain91 r gamma w+polyBoundaryX91 r gamma w+polyBoundaryY91 r gamma w := by
  have hP : 0≤gamma*(first w).prod*|Q broadMixed91 (last w)| :=
    mul_nonneg (mul_nonneg hg (pos_product w.1.2).le) (abs_nonneg _)
  unfold polyFull91 polyMain91 polyBoundaryX91 polyBoundaryY91 rankBoundary91
  by_cases h : (first w).length=r
  · by_cases hX : (1/2^15:ℝ)≤least (first w) <;> by_cases hY : (1/2^35:ℝ)≤least (last w)
    all_goals simp only [one_div] at hX hY
    all_goals first | have hx := not_le.mp hX | have hx := not_lt.mpr hX
    all_goals first | have hy := not_le.mp hY | have hy := not_lt.mpr hY
    all_goals simp [h,hX,hY,hx,hy] <;> nlinarith only [hP]
  · simp [h]

theorem Q_broad_decomp91 (l : Parts) :
    Q broadMixed91 l=Q broadG91 l-Q broadK091 l-Q broadH91 l := by
  have he : broadMixed91=(fun t=>broadG91 t-broadK091 t-broadH91 t) := by
    funext t
    unfold broadH91 broadK91
    ring
  rw [he]
  simp only [Q,diff_sub]

theorem prime_broad_le91 (w : Pair) :
    (if (first w).length=1 then |Q broadMixed91 (last w)| else 0)≤
      primeSmallAbs91 localRho91 broadMixed91 (first w) (last w)+
      primeAbs91 broadK091 (first w) (last w)+focusH91 w+focusEven91 w+focusOdd91 w := by
  by_cases h : (first w).length=1
  · rw [if_pos h]
    by_cases hr : localRho91≤least (last w)
    · simp only [primeSmallAbs91,primeAbs91,focusH91,focusEven91,focusOdd91,h,hr,true_and,and_true,
        if_true,not_lt_of_ge hr,if_false,zero_add]
      have H := (abs_sub (Q broadG91 (last w)-Q broadK091 (last w)) (Q broadH91 (last w))).trans
        (add_le_add_right (abs_sub _ _) _)
      rw [Q_broad_decomp91]
      rcases Nat.even_or_odd (last w).length with he|ho
      · rw [if_pos he,if_neg (Nat.not_odd_iff_even.mpr he)]
        linarith only [H]
      · rw [if_pos ho,if_neg (Nat.not_even_iff_odd.mpr ho)]
        linarith only [H]
    · simp only [primeSmallAbs91,primeAbs91,focusH91,focusEven91,focusOdd91,h,hr,true_and,
        if_true,lt_of_not_ge hr,if_false,false_and,zero_add,add_zero]
      exact le_add_of_nonneg_right (abs_nonneg _)
  · simp [h,primeSmallAbs91,primeAbs91,focusH91,focusEven91,focusOdd91]

#print axioms polyFull_le91
#print axioms Q_broad_decomp91
#print axioms prime_broad_le91
end EHReflect.Arithmetic.Frozen91
