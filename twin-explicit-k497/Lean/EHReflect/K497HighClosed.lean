import EHReflect.K497Transition39
import EHReflect.K497ProfileHigh
noncomputable section
namespace EHReflect.Resolution.K497Integration
theorem highClosed : HighCertificate :=
  high_from_jets (K497.reflectHighJets_of K497.transition39) (K497.broadHighJets_of K497.transition39)
#print axioms highClosed
end EHReflect.Resolution.K497Integration
