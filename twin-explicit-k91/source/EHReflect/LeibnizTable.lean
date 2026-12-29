import EHReflect.LeibnizJet
import EHReflect.QuantGlue

/-! Exact tables for the two smooth transition atoms and for the quotient. -/
noncomputable section
namespace EHReflect.Resolution.Leibniz
open Filter Topology Set

def atomCap : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 5
  | i+3 => atomPrice (i+3) 0

def denCap (n : ℕ) := 2*atomCap n

def quotCap : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | 2 => 81
  | 3 => 48735
  | 4 => 7329393
  | 5 => 1213894971
  | _ => 264981784617

theorem atom_three : atomPrice 3 0 = 1623 := by
  norm_num [atomPrice,Nat.factorial]
theorem atom_four : atomPrice 4 0 = 131223 := by
  norm_num [atomPrice,Nat.factorial]
theorem atom_five : atomPrice 5 0 = 17152023 := by
  norm_num [atomPrice,Nat.factorial]
theorem atom_six : atomPrice 6 0 = 3293958423 := by
  norm_num [atomPrice,Nat.factorial]

set_option maxHeartbeats 1600000 in
theorem sufficientCost {n : ℕ} (hl : 3 ≤ n) (hn : n ≤ 6) :
    (atomCap n + tail denCap quotCap n 0)*9 ≤ quotCap n := by
  interval_cases n <;>
    norm_num [tail,row,denCap,atomCap,quotCap,atom_three,atom_four,atom_five,atom_six]

theorem costMono {i n : ℕ} (hi : i ≤ n) (hn : n ≤ 6) : quotCap i ≤ quotCap n := by
  interval_cases n <;> interval_cases i <;> norm_num [quotCap]

theorem costNN {i : ℕ} (hi : i ≤ 6) : 0 ≤ quotCap i := by
  interval_cases i <;> norm_num [quotCap]

#print axioms atom_three
#print axioms atom_four
#print axioms atom_five
#print axioms atom_six
#print axioms sufficientCost
#print axioms costMono
#print axioms costNN

end EHReflect.Resolution.Leibniz
