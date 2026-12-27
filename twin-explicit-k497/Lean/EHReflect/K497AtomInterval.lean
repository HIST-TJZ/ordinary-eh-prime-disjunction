import EHReflect.K497AtomCritical
import EHReflect.ABudgetCurvatureBoxes
noncomputable section
namespace EHReflect.Resolution.K497
open Polynomial Set Real ABudget Interval
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
def intPoly : List ℤ → ℝ[X]
| [] => 0
| c::l => C (c:ℝ)+X*intPoly l
def hornerR (x : ℚ) : List ℤ→ℚ
| [] => 0
| c::l => (c:ℚ)+x*hornerR x l
theorem eval_intPoly (x : ℚ) (l : List ℤ) :
    (intPoly l).eval (x:ℝ)=(hornerR x l:ℝ) := by
  induction l with
  | nil => simp [intPoly,hornerR]
  | cons c l ih => simp [intPoly,hornerR,ih]
theorem degree_intPoly (l : List ℤ) : (intPoly l).natDegree≤l.length-1 := by
  induction l with
  | nil => simp [intPoly]
  | cons c l ih =>
    cases l with
    | nil => simp [intPoly]
    | cons d l =>
      rw [intPoly]
      refine natDegree_add_le_of_degree_le (by simp) ?_
      apply (natDegree_mul_le).trans
      simp only [natDegree_X,List.length_cons] at *
      omega
def hornerLoHi (a b : ℚ) : List ℤ → ℚ × ℚ
| [] => (0,0)
| c::l =>
  let q := hornerLoHi a b l
  ((c:ℚ)+min (min (a*q.1) (b*q.1)) (min (a*q.2) (b*q.2)),
   (c:ℚ)+max (max (a*q.1) (b*q.1)) (max (a*q.2) (b*q.2)))
theorem horner_enclose {a b : ℚ} {x : ℝ} (ha : (a:ℝ)≤x) (hb : x≤(b:ℝ))
    (l : List ℤ) : Holds ((hornerLoHi a b l).1:ℝ) ((hornerLoHi a b l).2:ℝ) ((intPoly l).eval x) := by
  induction l with
  | nil => simp [intPoly,hornerLoHi,Holds]
  | cons c l ih =>
    have h := Interval.mul (show Holds (a:ℝ) (b:ℝ) x from ⟨ha,hb⟩) ih
      (show min (min ((a:ℝ)*((hornerLoHi a b l).1:ℝ)) ((b:ℝ)*((hornerLoHi a b l).1:ℝ)))
        (min ((a:ℝ)*((hornerLoHi a b l).2:ℝ)) ((b:ℝ)*((hornerLoHi a b l).2:ℝ))) ≤ _ from le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (min_le_right _ _) (min_le_left _ _))
      (le_trans (min_le_left _ _) (min_le_right _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _))
      (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _))
    simp only [hornerLoHi,intPoly,eval_add,eval_C,eval_mul,eval_X,Rat.cast_add,Rat.cast_intCast,Rat.cast_min,Rat.cast_max,Rat.cast_mul]
    exact ⟨add_le_add_left h.1 _, add_le_add_left h.2 _⟩
#print axioms degree_intPoly
#print axioms horner_enclose
end EHReflect.Resolution.K497
