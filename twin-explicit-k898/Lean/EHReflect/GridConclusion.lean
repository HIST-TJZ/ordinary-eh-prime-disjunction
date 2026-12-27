import EHReflect.GridActual
import EHReflect.GridContract

/-! A sufficient exponent using multinomial square control on the switched boards. -/
noncomputable section
namespace EHReflect.Resolution.Lattice
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open StandardProblem Separate

theorem account : Coupling.Account 154 155 1053 1233 19675 29464 49343 1750 1763 14 := by
  exact ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,by decide,by decide⟩

theorem selection : Mesh 154 155 1053 1750 1763 1715 15466 14 1749 542 := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem lattice_result : FixedResult latticeLevel :=
  Lattice.sufficient account selection Beta.face (e:=78914) (by decide)

theorem lattice_theta (he : ThetaAt latticeLevel) : CentralPair ∧ GapOrSums :=
  lattice_result.2.2 _ le_rfl lattice_result.2.1 (Or.inl he)

theorem lattice_psi (he : PsiAt latticeLevel) : CentralPair ∧ GapOrSums :=
  lattice_result.2.2 _ le_rfl lattice_result.2.1 (Or.inr he)

#print axioms account
#print axioms selection
#print axioms lattice_result
#print axioms lattice_theta
#print axioms lattice_psi

end EHReflect.Resolution.Lattice
