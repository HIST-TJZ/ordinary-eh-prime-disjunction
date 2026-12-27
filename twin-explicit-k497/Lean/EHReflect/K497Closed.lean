import EHReflect.K497Marked
import EHReflect.K497FinalRevised
import EHReflect.K497EnergyClosed
import EHReflect.K497BoundaryClosed
import EHReflect.K497HighClosed
import EHReflect.K497K1ClosedB
import EHReflect.K497K1ClosedH
noncomputable section
namespace EHReflect.Resolution.K497Integration
open K497 Radius StandardProblem
theorem low_closed (hb : (k2Bill false:ℝ)/k2den≤385/100)
    (hr : (k2Bill true:ℝ)/k2den≤119/10) : LowCertificateRevised :=
  ⟨⟨broad_rem_closed,broad_marked_closed hb,broad_unit_closed⟩,
   ⟨reflect_rem_closed,reflect_marked_closed hr,reflect_unit_closed⟩,broad_ref_closed,reflect_ref_closed⟩
theorem K497_closed_from_bills (hb : (k2Bill false:ℝ)/k2den≤385/100)
    (hr : (k2Bill true:ℝ)/k2den≤119/10) :
    FixedResult (1-1/((2^497:ℕ):ℝ)) :=
  K497_from_certificates_revised Rate.energy_closed (low_closed hb hr) boundaryClosed highClosed
#print axioms K497_closed_from_bills
end EHReflect.Resolution.K497Integration
