import EHReflect.K497AtomCert
noncomputable section
namespace EHReflect.Resolution.K497
open Polynomial Set Real ABudget Leibniz
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unnecessarySeqFocus false
def atomBoxes4 : Fin 4 → RootBox :=
  fun i => ([⟨(942234458650459419880408315253:ℚ)/1267650600228229401496703205376,(471117229325229709940204158109:ℚ)/633825300114114700748351602688,0,(389699:ℚ)/524288⟩, ⟨(3259934661010732215236314500273:ℚ)/1267650600228229401496703205376,(1629967330505366107618157250385:ℚ)/633825300114114700748351602688,2,(299701:ℚ)/524288⟩, ⟨(1816283046148490415275352747485:ℚ)/316912650057057350374175801344,(3632566092296980830550705495013:ℚ)/633825300114114700748351602688,5,(95837:ℚ)/131072⟩, ⟨(3471427675077358683428982575159:ℚ)/316912650057057350374175801344,(13885710700309434733715930301589:ℚ)/1267650600228229401496703205376,10,(500115:ℚ)/524288⟩] : List RootBox).getD i.val ⟨0,0,0,0⟩
theorem atomBoxValid4 (i : Fin 4) : boxValid 4 676 (atomBoxes4 i) := by
  fin_cases i <;> decide +kernel
theorem atomBound4 (x : ℝ) : |D 4 expNegInvGlue x|≤((676:ℚ):ℝ) := by
  apply atom_cert_bound (n:=4) (C:=676) (s:=atomBoxes4) (by decide)
  · rw [atomPoly];simp
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact atomBoxValid4
  · decide +kernel
#print axioms atomBound4
end EHReflect.Resolution.K497
