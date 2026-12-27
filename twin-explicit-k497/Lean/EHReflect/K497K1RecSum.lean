import EHReflect.K497K1NumericB
namespace EHReflect.Resolution.K497
open Finset

def sumNR : ℕ→(ℕ→ℕ)→ℕ | 0,_=>0 | n+1,f=>sumNR n f+f n

theorem sumNR_eq (n : ℕ) (f : ℕ→ℕ) : sumNR n f=∑ i∈range n,f i := by
  induction n with
  | zero=>simp [sumNR]
  | succ n ih=>rw [sumNR,sum_range_succ,ih]

def fastRowRecB (i : ℕ) := sumNR (200-(i+1)) (fun k=>(gapInt lowB highB i (i+1+k))^2*weightB k)
theorem fastRowRecB_eq (i : ℕ) : fastRowRecB i=fastRowB i := by unfold fastRowRecB fastRowB;exact sumNR_eq _ _
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- A single equality, checked with the kernel; no native evaluator.
theorem trialB : fastRowRecB 0=rowsB 0 := by rfl
end EHReflect.Resolution.K497
