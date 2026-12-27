import EHReflect.K497AtomCert
noncomputable section
namespace EHReflect.Resolution.K497
open Polynomial Set Real ABudget Leibniz
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unnecessarySeqFocus false
def atomBoxes1 : Fin 1 → RootBox :=
  fun i => ([⟨(2535301200456458802993406410751:ℚ)/1267650600228229401496703205376,(2535301200456458802993406410753:ℚ)/1267650600228229401496703205376,1,(1048575:ℚ)/1048576⟩] : List RootBox).getD i.val ⟨0,0,0,0⟩
theorem atomBoxValid1 (i : Fin 1) : boxValid 1 1 (atomBoxes1 i) := by
  fin_cases i <;> decide +kernel
theorem atomBound1 (x : ℝ) : |D 1 expNegInvGlue x|≤((1:ℚ):ℝ) := by
  apply atom_cert_bound (n:=1) (C:=1) (s:=atomBoxes1) (by decide)
  · rw [atomPoly];simp
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact atomBoxValid1
  · decide +kernel
#print axioms atomBound1
end EHReflect.Resolution.K497
