import EHReflect.Contract
import EHReflect.PsiStatement

/-! These applications require definitional equality with the
independently elaborated statement in Contract.lean. -/
namespace StandardProblem

theorem theta_gap_or_sums : ThetaEH → GapOrSums :=
  EHReflect.explicit_prime_disjunction

theorem psi_gap_or_sums : PsiEH → GapOrSums :=
  EHReflect.mangoldt_prime_disjunction

theorem theta_central : ThetaEH → CentralPair :=
  EHReflect.explicit_central_pair

theorem psi_central : PsiEH → CentralPair :=
  EHReflect.mangoldt_central_pair

theorem equivalence : ThetaEH ↔ PsiEH :=
  EHReflect.ordinary_iff_real.symm.trans EHReflect.ordinary_iff_mangoldt

#print axioms theta_gap_or_sums
#print axioms psi_gap_or_sums
#print axioms theta_central
#print axioms psi_central
#print axioms equivalence
end StandardProblem
