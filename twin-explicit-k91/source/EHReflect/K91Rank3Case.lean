import EHReflect.K91Rank3CaseAux
import EHReflect.K91NumericBase
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Limit Finset Filter Topology
open DirectMark224 Resolution.Aux224

private abbrev dLocal91 : ℝ := (Resolution.K91.d:ℝ)
private abbrev fLocal91 : ℝ := (Resolution.K91.f:ℝ)
private theorem eh_at_local91 {δ : ℝ} (he : EHAt (2^91)) (hd : fLocal91≤δ) : EHAt (stride224 δ) := by
  apply supported224 (n:=2^91-3) (by decide) (by decide) he
  have hf : fine224 (2^91-3)=fLocal91 := by norm_num [fLocal91,fine224,Resolution.K91.f]
  rw [hf]
  exact hd
theorem rank3_case91 {ι : Type*} {u : Filter ι} {S : ι→ℕ}
    (he : EHAt (2^91)) (hS : Tendsto S u atTop) (hX : ∀ᶠ i in u,GoodBase (S i)) :
    ∀ᶠ i in u,∀ j∈(Finset.univ : Finset (Fin 4)),
      Batch.incomeGeneric aux (absBatch91 (S i) (1/100) 1 1 broadMixed91 j) false
        (boundaryPay91 (2/3) (1/2) false) (1/20)
        (Mode.reverse false dLocal91) (S i) 2≤
          (101/100)/(1/20)*absE91 (326/10) 142000 (1/100) 1 1 1 j*(2/3)^2+1 := by
  let e : ℝ := 1/10^6
  let o := Mode.reverse false dLocal91
  have ho : o.Allowed := by norm_num [o,Mode.Allowed,dLocal91,Resolution.K91.d]
  have he' := eh_at_local91 (δ:=e) he (by norm_num [e,fLocal91,Resolution.K91.f])
  exact rank3_case_aux91 he' ho (by norm_num [e]) hS hX
    (by norm_num [broadHi91,e,o,Mode.loss,dLocal91,Resolution.K91.d])
#print axioms rank3_case91
end EHReflect.Arithmetic.Frozen91
