import EHReflect.K497RetainAtRevised
import EHReflect.K497FinalAt
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 3000
namespace EHReflect.Resolution.K497Integration
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments StandardProblem

theorem eventuallyAtRevised (cert : Rate.EnergyCertificate_split) (low : LowCertificateRevised)
    (boundary : BoundaryCertificate) (high : HighCertificate) (he : EHAt (level fineIndex)) :
    ∀ᶠ N : ℕ in atTop, ¬ Bad N := by
  by_contra hx
  have hh : ∀ M : ℕ,∃ N : ℕ,M≤N ∧ Bad N := by
    intro M
    by_contra! hm
    exact hx (eventually_atTop.mpr ⟨M,hm⟩)
  choose S hS bad using hh
  have htop : Tendsto S anchor atTop :=
    (tendsto_atTop_mono hS tendsto_id).mono_left (Ultrafilter.of_le _)
  have hX : ∀ᶠ i in (anchor:Filter ℕ),GoodBase (S i) := Eventually.of_forall fun i=>(bad i).1
  exact terminalAt he htop bad (retainAtRevised cert low he htop bad (boundary.bound he htop hX) high.pointwise)

theorem resultAtRevised (cert : Rate.EnergyCertificate_split) (low : LowCertificateRevised)
    (boundary : BoundaryCertificate) (high : HighCertificate) :
    FixedResult (thresholdAt fineIndex) := by
  obtain ⟨hp,hq⟩ := thresholdAt_bounds fineIndex
  refine ⟨hp,hq,?_⟩
  intro θ hl hu he
  have ha := thresholdAt_level fineIndex hl (he.elim id ((Psi.level_iff hu).mpr))
  have hx := eventuallyAtRevised cert low boundary high ha
  refine ⟨?_,disjunction_of_eventually_not_bad hx⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp hx
  refine ⟨M,?_⟩
  intro N hn hd
  by_contra hh
  exact hM N hn ⟨hd,fun n h hp=>hh ⟨n,h.1,h.2,hp⟩⟩

theorem K497_from_certificates_revised (cert : Rate.EnergyCertificate_split) (low : LowCertificateRevised)
    (boundary : BoundaryCertificate) (high : HighCertificate) :
    FixedResult (1-1/((2^497:ℕ):ℝ)) :=
  enlarge index497 (resultAtRevised cert low boundary high)
#print axioms K497_from_certificates_revised
end EHReflect.Resolution.K497Integration
