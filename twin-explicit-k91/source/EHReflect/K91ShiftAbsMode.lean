import EHReflect.K91ShiftProfile
import EHReflect.K91UniformAbsEvent
import EHReflect.K91NumericBase
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Limit Filter Topology MeasureTheory Set
open scoped ContDiff
open Resolution.Mirror

private abbrev dLocal91 : ℝ := (Resolution.K91.d:ℝ)
private abbrev fLocal91 : ℝ := (Resolution.K91.f:ℝ)
private theorem eh_at_local91 {δ : ℝ} (he : EHAt (2^91)) (hd : fLocal91≤δ) : EHAt (stride224 δ) := by
  apply supported224 (n:=2^91-3) (by decide) (by decide) he
  have hf : fine224 (2^91-3)=fLocal91 := by norm_num [fLocal91,fine224,Resolution.K91.f]
  rw [hf]
  exact hd

theorem shiftedSymE_abs_mode91 {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
    (he : EHAt (2^91)) (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u:Filter ι),GoodBase (S i)) :
    ∃ C : ℝ, ∀ᶠ i in (u:Filter ι),∀ t,|t|≤1/1000→
      ((Mode.reverse false dLocal91).row (Arithmetic.board (S i))).eval (fun z=>|Q (fun x=>deriv symE91 (x+t)) ((Mode.reverse false dLocal91).a z)*Q broadMixed91 ((Mode.reverse false dLocal91).c z)|)≤C := by
  let o := Mode.reverse false dLocal91
  let r : ℝ := 1/1000
  have ho : o.Allowed := by norm_num [o,Mode.Allowed,dLocal91,Resolution.K91.d]
  have he' := eh_at_local91 (δ:=r) he (by norm_num [r,fLocal91,Resolution.K91.f])
  have he0 : EHAt (stride r) := he.weaken (stride_ge r) (by norm_num [stride,r])
  obtain ⟨B,hB⟩ := shiftedSymE_profile91
  obtain ⟨D,hD⟩ := Four.smooth_cost (b:=broadHi91) broadMixed_smooth91 (fun x hx=>broadMixed_zero91 hx.le) 5
  have hG : ShortProfile D 1 broadHi91 broadMixed91 := shortProfile_fromCost91 hD
    (by norm_num [broadHi91]) (fun x hx=>broadMixed_zero91 hx.le)
  obtain ⟨C,hC⟩ := uniform_abs_event91 (o:=o) (r:=r) (w:=1/10) (v:=broadHi91)
    (fun t x=>deriv symE91 (x+t)) he0 he' ho hS hX (by norm_num [r]) (by norm_num [r]) hB hG
    (by norm_num [broadHi91]) (by norm_num [r,o,Mode.loss,dLocal91,Resolution.K91.d])
    (by norm_num [broadHi91,r,o,Mode.loss,dLocal91,Resolution.K91.d])
  exact ⟨C,hC⟩

#print axioms shiftedSymE_abs_mode91

end EHReflect.Arithmetic.Frozen91
