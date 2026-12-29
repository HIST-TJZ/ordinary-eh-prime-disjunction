import EHReflect.K91NumericBase
noncomputable section
namespace EHReflect.Resolution.K91
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def expTerm (x : ℚ) : ℕ→ℚ
| 0 => 1
| n+1 => expTerm x n*x/((n:ℚ)+1)
def expSum (x : ℚ) : ℕ→ℚ
| 0 => 1
| n+1 => expSum x n+expTerm x (n+1)
def expTail (x : ℚ) : ℚ := expTerm x 200*x/201/(1-x/202)
def enegLo (x : ℚ) : ℚ := 1/(expSum x 200+expTail x)
def enegHi (x : ℚ) : ℚ := 1/(expSum x 200)
-- These are exact rational evaluations of the Taylor/geometric tail formula, not the analytic exp proof.
theorem expPos02 : 1/enegLo (1/50)≤10203/10000 := by decide +kernel
theorem expPos04 : 1/enegLo (1/25)≤10409/10000 := by decide +kernel
#print axioms expPos02
#print axioms expPos04
end EHReflect.Resolution.K91
