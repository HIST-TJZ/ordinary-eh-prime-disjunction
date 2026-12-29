import EHReflect.FractionCoefficients
import EHReflect.BandSum

/-! The exact marked recursion at a positive cutoff. Rank i+1 carries weight (3/4)^(i+1). -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

def weight (i : ℕ) := tilt^(i+1)
def total (m : ℕ) (u s : ℝ) (F : ℝ → ℝ) := rankTotal m u s weight (rankSq F)
def restRank (m : ℕ) (u s : ℝ) (F : ℝ → ℝ) (x : ℝ) :=
  sieveGate u x (total m u (s-x) (stepDiff F x))

theorem weightNN (i : ℕ) : 0 ≤ weight i := (pow_pos tilt_pos _).le

theorem restRank_eq (m : ℕ) (u s : ℝ) (F : ℝ → ℝ) :
    restRank m u s F = fun h => ∑ n ∈ range m, weight n * gateSlice n u s (rankSq F) h := by
  funext h
  by_cases hh : u < h <;>
    simp [restRank,total,rankTotal,gateSlice,rankSq,Q_step,sieveGate,hh]
  rfl

variable {u s : ℝ} {F : ℝ → ℝ}

theorem restRank_int (hu : 0 < u) (hs : 0 ≤ s) (hs' : s ≤ 1) (hF : ProfileTest F) (m : ℕ) :
    IntervalIntegrable (restRank m u s F) volume 0 s := by
  rw [restRank_eq]
  have hi := IntervalIntegrable.sum (range m) (f:=fun i h => weight i*gateSlice i u s (rankSq F) h)
    (fun i _ => (gateSlice_int (n:=i) hu hs hs' (rankSq_test hF (i+2))).const_mul _)
  convert hi using 1
  funext h
  rw [Finset.sum_apply]

theorem splitRank (hu : 0 < u) (hs : 0 < s) (hs' : s ≤ 1) (hF : ProfileTest F) (m : ℕ) :
    s * total (m+1) u s F = tilt*(sieveGate u s ((F 0-F s)^2) +
      ∫ h in (0:ℝ)..s, restRank m u s F h) := by
  have hi (i : ℕ) (_ : i ∈ range m) : IntervalIntegrable
      (fun h => weight i*gateSlice i u s (rankSq F) h) volume 0 s :=
    (gateSlice_int (n:=i) hu hs.le hs' (rankSq_test hF (i+2))).const_mul _
  rw [total,rankTotal,sum_range_succ',mul_add,add_comm,restRank_eq,
    intervalIntegral.integral_finset_sum hi,mul_add,mul_sum,mul_sum]
  congr 1
  · rw [mul_left_comm,natInt_atom hs,weight,Nat.zero_add,pow_one,rankSq,Q_single]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm,natInt_split hu hs.le hs' (rankSq_test hF _) (Q_pow_symm _ _),
    intervalIntegral.integral_const_mul,weight,weight,pow_succ' _ (i+1),mul_assoc]

#print axioms weightNN
#print axioms restRank_eq
#print axioms restRank_int
#print axioms splitRank
end EHReflect.Fractional
