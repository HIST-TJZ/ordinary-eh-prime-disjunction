import EHReflect.K497AtomInterval
import Mathlib.Data.Complex.ExponentialBounds
noncomputable section
namespace EHReflect.Resolution.K497
open Polynomial Real Set ABudget Interval
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
def weightedList (k : ℤ) : List ℤ → List ℤ
| [] => []
| c::l => k*c::weightedList (k+1) l
def subList : List ℤ → List ℤ → List ℤ
| [],l => l.map Neg.neg
| l,[] => l
| a::l,b::m => (a-b)::subList l m
theorem intPoly_neg (l : List ℤ) : intPoly (l.map Neg.neg) = -intPoly l := by
  induction l with
  | nil => simp [intPoly]
  | cons c l ih => simp [intPoly,ih];ring
theorem intPoly_sub (l m : List ℤ) :
    intPoly (subList l m)=intPoly l-intPoly m := by
  induction l generalizing m with
  | nil => simp [subList,intPoly,intPoly_neg]
  | cons a l ih =>
    cases m with
    | nil => simp [subList,intPoly]
    | cons b m => simp [subList,intPoly,ih];ring
theorem intPoly_weighted (k : ℤ) (l : List ℤ) :
    intPoly (weightedList k l)=C (k:ℝ)*intPoly l + X * derivative (intPoly l) := by
  induction l generalizing k with
  | nil => simp [weightedList,intPoly]
  | cons a l ih =>
    simp only [weightedList,intPoly,ih,Int.cast_mul,Int.cast_add,Int.cast_one,
      derivative_add,derivative_C,derivative_mul,derivative_X,zero_add,one_mul,map_mul,map_add,map_one]
    ring
theorem intPoly_derivative (l : List ℤ) :
    derivative (intPoly l)=intPoly (weightedList 1 l.tail) := by
  cases l with
  | nil => simp [intPoly,weightedList]
  | cons a l =>
    simp only [intPoly,List.tail_cons,intPoly_weighted,Int.cast_one,map_one,one_mul,
      derivative_add,derivative_C,derivative_mul,derivative_X,zero_add]
theorem intPoly_zeros (n : ℕ) (l : List ℤ) :
    intPoly (List.replicate n 0 ++ l)=X^n*intPoly l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,intPoly,Int.cast_zero,map_zero,zero_add,ih,pow_succ']
    ring
def atomList : ℕ→List ℤ
| 0 => [1]
| n+1 => 0::0::subList (atomList n) (weightedList 1 (atomList n).tail)
def criticalList (n : ℕ) : List ℤ :=
  subList (weightedList 1 (atomList n).tail) (atomList n)
def rootList (n : ℕ) : List ℤ := (criticalList n).drop n
theorem atomList_eq (n : ℕ) : atomPoly n = intPoly (atomList n) := by
  induction n with
  | zero => simp [atomPoly,atomList,intPoly]
  | succ n ih =>
    rw [atomPoly,ih,intPoly_derivative,atomList,intPoly,intPoly,intPoly_sub]
    simp
    ring
theorem critical_factor {n : ℕ}
    (h : criticalList n=List.replicate n 0 ++ rootList n) :
    (atomPoly n).derivative-atomPoly n=X^n*intPoly (rootList n) := by
  rw [atomList_eq,intPoly_derivative,←intPoly_sub,←criticalList,h,intPoly_zeros]

def expLower (k : ℕ) (r : ℚ) : ℚ :=
  ((27182818283:ℚ)/10^10)^k*(1+r+r^2/2+r^3/6+r^4/24+r^5/120+r^6/720)
theorem expLower_le {k : ℕ} {r : ℚ} (hr : 0≤r) {x : ℝ}
    (hx : (k:ℝ)+(r:ℝ)≤x) : (expLower k r:ℝ)≤Real.exp x := by
  have hh := Real.sum_le_exp_of_nonneg (show 0≤(r:ℝ) by exact_mod_cast hr) 7
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  have hsmall : 1+(r:ℝ)+(r:ℝ)^2/2+(r:ℝ)^3/6+(r:ℝ)^4/24+(r:ℝ)^5/120+(r:ℝ)^6/720≤Real.exp r := by
    linarith only [hh]
  have hbig : ((27182818283:ℝ)/10^10)^k≤Real.exp k := by
    rw [←Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) ((show (27182818283:ℝ)/10^10≤2.7182818283 by norm_num).trans Real.exp_one_gt_d9.le) _
  unfold expLower
  push_cast
  exact (mul_le_mul hbig hsmall (by positivity) (Real.exp_pos _).le).trans
    (by rw [←Real.exp_add];exact Real.exp_le_exp.mpr hx)
#print axioms critical_factor
#print axioms expLower_le
end EHReflect.Resolution.K497
