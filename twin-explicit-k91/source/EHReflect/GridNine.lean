import EHReflect.GridRank

/-! Extend the transition derivative budget from order six to order nine. All entries are proved from the finite Pascal recursion. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments Resolution Resolution.Leibniz Set

def caps : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | 2 => 81
  | 3 => 48735
  | 4 => 7329393
  | 5 => 1213894971
  | 6 => 264981784617
  | 7 => 72127103198283
  | 8 => 23718012332350833
  | _ => 9432102848247311211

set_option maxHeartbeats 3400000 in
theorem atom_high : atomPrice 7 0 = 872841529623 ∧
    atomPrice 8 0 = 305101911558423 ∧ atomPrice 9 0 = 136001977271814423 := by
  norm_num [atomPrice,Nat.factorial]

set_option maxHeartbeats 5000000 in
theorem quotient_high {i : ℕ} (hl : 7 ≤ i) (hu : i ≤ 9) :
    (atomCap i + tail denCap caps i 0)*9 ≤ caps i := by
  obtain ⟨ha,hb,hc⟩ := atom_high
  interval_cases i <;>
    norm_num [tail,row,denCap,atomCap,caps,atom_three,atom_four,atom_five,atom_six,ha,hb,hc]

theorem new_derivative (i : ℕ) (hi : i ≤ 9) (x : ℝ) :
    |D i Real.smoothTransition x| ≤ caps i := by
  induction i using Nat.strong_induction_on generalizing x with
  | h i ih =>
    by_cases h : i ≤ 6
    · exact (transitionD i h x).trans_eq (by interval_cases i <;> norm_num [quotCap,caps])
    have he : (fun t => Sharp.den t*Real.smoothTransition t) = expNegInvGlue := by
      funext t
      rw [mul_comm]
      exact div_mul_cancel₀ _ (Sharp.den_pos t).ne'
    exact divideStep (tower fun n => ⟨_,denomJet n⟩) smoothTower he
      (fun t => (Sharp.den_pos t).ne') glue_denom denD atomD
      (fun i' hi' y => ih i' hi' (by omega) y) (quotient_high (by omega) hi) x

theorem nine : Jet univ 9 (2^64) Real.smoothTransition :=
  uniform smoothTower (by positivity) (fun i hi x =>
    (new_derivative i hi x).trans (by interval_cases i <;> norm_num [caps]))

#print axioms atom_high
#print axioms quotient_high
#print axioms new_derivative
#print axioms nine
end EHReflect.Grid
