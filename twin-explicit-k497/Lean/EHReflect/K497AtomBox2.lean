import EHReflect.K497AtomCert
noncomputable section
namespace EHReflect.Resolution.K497
open Polynomial Set Real ABudget Leibniz
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unnecessarySeqFocus false
def atomBoxes2 : Fin 2 → RootBox :=
  fun i => ([⟨(200914569355526430356292478225:ℚ)/158456325028528675187087900672,(200914569355526430356292478291:ℚ)/158456325028528675187087900672,1,(280965:ℚ)/1048576⟩, ⟨(749823380815645620766234925741:ℚ)/158456325028528675187087900672,(749823380815645620766234925807:ℚ)/158456325028528675187087900672,4,(383805:ℚ)/524288⟩] : List RootBox).getD i.val ⟨0,0,0,0⟩
theorem atomBoxValid2 (i : Fin 2) : boxValid 2 3 (atomBoxes2 i) := by
  fin_cases i <;> decide +kernel
theorem atomBound2 (x : ℝ) : |D 2 expNegInvGlue x|≤((3:ℚ):ℝ) := by
  apply atom_cert_bound (n:=2) (C:=3) (s:=atomBoxes2) (by decide)
  · rw [atomPoly];simp
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact atomBoxValid2
  · decide +kernel
#print axioms atomBound2
end EHReflect.Resolution.K497
