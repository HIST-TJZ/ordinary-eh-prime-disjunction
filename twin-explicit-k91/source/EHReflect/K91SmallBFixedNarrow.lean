import EHReflect.K91SmallBMode
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Limit Filter Topology
open DirectMark224
private abbrev dLocal91 : ℝ := (Resolution.K91.d:ℝ)
theorem compact_smallB_mode_eq91 (X : ℕ) :
    ((Mode.reverse false dLocal91).row (Arithmetic.board X)).eval
      (fun w=>primeSmallAbs91 localRho91 broadMixed91 ((Mode.reverse false dLocal91).a w) ((Mode.reverse false dLocal91).c w)) =
    ((Arithmetic.board X).switched dLocal91).eval (fun w=>primeSmallAbs91 localRho91 broadMixed91 (first w) (last w)) := rfl
theorem compact_smallB_event91 {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
    (he : EHAt (2^91)) (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u:Filter ι),GoodBase (S i)) :
    ∀ᶠ i in (u:Filter ι),((Arithmetic.board (S i)).switched dLocal91).eval
      (fun w=>primeSmallAbs91 localRho91 broadMixed91 (first w) (last w))≤54314/1000 := by
  filter_upwards [compact_smallB_mode_event91 he hS hX] with i hi
  rw [compact_smallB_mode_eq91] at hi
  exact hi
#print axioms compact_smallB_event91
end EHReflect.Arithmetic.Frozen91
