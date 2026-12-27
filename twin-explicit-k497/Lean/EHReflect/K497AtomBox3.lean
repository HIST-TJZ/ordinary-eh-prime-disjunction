import EHReflect.K497AtomCert
noncomputable section
namespace EHReflect.Resolution.K497
open Polynomial Set Real ABudget Leibniz
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unnecessarySeqFocus false
def atomBoxes3 : Fin 3 → RootBox :=
  fun i => ([⟨(1186295608427828636050597525543:ℚ)/1267650600228229401496703205376,(593147804213914318025298763045:ℚ)/633825300114114700748351602688,0,(30665:ℚ)/32768⟩, ⟨(4190101534320827699826794459735:ℚ)/1267650600228229401496703205376,(4190101534320827699826794459861:ℚ)/1267650600228229401496703205376,3,(160121:ℚ)/524288⟩, ⟨(614713128749381030130190404935:ℚ)/79228162514264337593543950336,(1229426257498762060260380809957:ℚ)/158456325028528675187087900672,7,(198907:ℚ)/262144⟩] : List RootBox).getD i.val ⟨0,0,0,0⟩
theorem atomBoxValid3 (i : Fin 3) : boxValid 3 31 (atomBoxes3 i) := by
  fin_cases i <;> decide +kernel
theorem atomBound3 (x : ℝ) : |D 3 expNegInvGlue x|≤((31:ℚ):ℝ) := by
  apply atom_cert_bound (n:=3) (C:=31) (s:=atomBoxes3) (by decide)
  · rw [atomPoly];simp
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact atomBoxValid3
  · decide +kernel
#print axioms atomBound3
end EHReflect.Resolution.K497
