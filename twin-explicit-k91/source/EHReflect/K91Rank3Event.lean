import EHReflect.K91Rank3EventModeSplit
import EHReflect.K91Rank3ModeEq
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Limit Filter Topology
private abbrev dLocal91 : ℝ := (Resolution.K91.d:ℝ)
theorem rank3_abs_bound91 {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
    (he : EHAt (2^91)) (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u:Filter ι),GoodBase (S i)) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ i in (u:Filter ι),((Arithmetic.board (S i)).switched dLocal91).eval
      (fun w=>anyRankAbs91 3 broadMixed91 (first w) (last w))≤C := by
  obtain ⟨C,hC,H⟩ := rank3_abs_bound_mode_split91 he hS hX
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with i hi
  rw [rank3_mode_eval_eq91] at hi
  exact hi
#print axioms rank3_abs_bound91
end EHReflect.Arithmetic.Frozen91
