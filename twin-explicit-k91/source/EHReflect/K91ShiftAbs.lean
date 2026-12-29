import EHReflect.K91ShiftAbsMode
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Limit Filter Topology
open Resolution.Mirror
private abbrev dLocal91 : ℝ := (Resolution.K91.d:ℝ)
theorem shift_mode_eq91 (X : ℕ) (t : ℝ) :
    ((Mode.reverse false dLocal91).row (Arithmetic.board X)).eval
        (fun z=>|Q (fun x=>deriv symE91 (x+t)) ((Mode.reverse false dLocal91).a z)*Q broadMixed91 ((Mode.reverse false dLocal91).c z)|)=
    ((Arithmetic.board X).switched dLocal91).eval (fun z=>|diff (first z) (deriv symE91) t*Q broadMixed91 (last z)|) := by
  have h : (fun z : Pair=>|Q (fun x=>deriv symE91 (x+t)) (first z)*Q broadMixed91 (last z)|) =
      (fun z=>|diff (first z) (deriv symE91) t*Q broadMixed91 (last z)|) := by
    funext z
    unfold Q
    rw [diff_shift,zero_add]
  have H : ((Mode.reverse false dLocal91).row (Arithmetic.board X)).eval
        (fun z=>|Q (fun x=>deriv symE91 (x+t)) ((Mode.reverse false dLocal91).a z)*Q broadMixed91 ((Mode.reverse false dLocal91).c z)|)=
    ((Arithmetic.board X).switched dLocal91).eval (fun z=>|Q (fun x=>deriv symE91 (x+t)) (first z)*Q broadMixed91 (last z)|) := rfl
  exact H.trans (congrArg (fun F : Pair→ℝ=>((Arithmetic.board X).switched dLocal91).eval F) h)
theorem shiftedSymE_abs91 {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
    (he : EHAt (2^91)) (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u:Filter ι),GoodBase (S i)) :
    ∃ C : ℝ, ∀ᶠ i in (u:Filter ι),∀ t,|t|≤1/1000→
      ((Arithmetic.board (S i)).switched dLocal91).eval (fun z=>|diff (first z) (deriv symE91) t*Q broadMixed91 (last z)|)≤C := by
  obtain ⟨C,H⟩ := shiftedSymE_abs_mode91 he hS hX
  refine ⟨C,?_⟩
  filter_upwards [H] with i hi
  intro t ht
  have h := hi t ht
  rw [shift_mode_eq91] at h
  exact h
#print axioms shiftedSymE_abs91
end EHReflect.Arithmetic.Frozen91
