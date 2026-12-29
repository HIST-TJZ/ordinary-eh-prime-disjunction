import EHReflect.K91ColumnNumbers
import EHReflect.K91OneColumnEvent
import EHReflect.K91NumericBase
import EHReflect.K91K0Profile
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Limit Filter Topology
open scoped ContDiff
open DirectMark224

private abbrev dLocal91 : ℝ := (Resolution.K91.d:ℝ)
private abbrev fLocal91 : ℝ := (Resolution.K91.f:ℝ)
private theorem eh_at_local91 {δ : ℝ} (he : EHAt (2^91)) (hd : fLocal91≤δ) : EHAt (stride224 δ) := by
  apply supported224 (n:=2^91-3) (by decide) (by decide) he
  have hf : fine224 (2^91-3)=fLocal91 := by norm_num [fLocal91,fine224,Resolution.K91.f]
  rw [hf]
  exact hd
theorem compact_K0_mode_event91 {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
    (he : EHAt (2^91)) (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u:Filter ι),GoodBase (S i)) :
    ∀ᶠ i in (u:Filter ι),((Mode.reverse false dLocal91).row (Arithmetic.board (S i))).eval
      (fun w=>primeAbs91 broadK091 ((Mode.reverse false dLocal91).a w) ((Mode.reverse false dLocal91).c w))≤8774/1000 := by
  let e : ℝ := 1/10^6
  let o := Mode.reverse false dLocal91
  have ho : o.Allowed := by norm_num [o,Mode.Allowed,dLocal91,Resolution.K91.d]
  have he' := eh_at_local91 (δ:=e) he (by norm_num [e,fLocal91,Resolution.K91.f])
  obtain ⟨B,hB⟩ := K0_cost91
  have H := primeAbs_event91 (u:=(u:Filter ι)) (S:=S) (δ:=e) (G:=broadK091) (B:=B) (r:=1/4) (E1:=74/10000) (E2:=382/10) (o:=o) (eps:=1/10^5) he' ho (by norm_num [e]) hS hX
    (w:=localWK91) (v:=cutK091) (l0:=712612/10^8) (l1:=614994/10^5)
    (by norm_num [localWK91]) (by norm_num [localWK91]) (by norm_num [cutK091])
    (by norm_num [cutK091]) (by norm_num [cutK091]) (by norm_num)
    (by norm_num) (by norm_num) hB K0_ends91 K0_support91
    (show energy497 broadK091≤74/10000 from broadK0Energy1_91)
    (show cumulative (deriv (deriv broadK091)) 1≤382/10 from broadK0Energy2_91)
    (by norm_num [localWK91,cutK091,e,o,Mode.loss,dLocal91,Resolution.K91.d]) (by norm_num)
  have hp : (101/100)/localWK91 * rate cutK091 (712612/10^8) (614994/10^5) (74/10000) (382/10)+1/10^5≤8774/1000 :=
    (add_le_add_right rateK0_bound91 (1/10^5)).trans (by norm_num)
  exact H.mono (fun i hi=>hi.trans hp)

#print axioms compact_K0_mode_event91


end EHReflect.Arithmetic.Frozen91
