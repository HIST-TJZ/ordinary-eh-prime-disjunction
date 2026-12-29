import EHReflect.K91CompactAbs
import EHReflect.K91SymEnergyActual
import EHReflect.K91TaperEnergy
import EHReflect.K91SignedMain
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Limit Filter Topology
open scoped ContDiff
open DirectMark224

def cutE91 : ℝ := 6131/10^6
def cutB91 : ℝ := 67/6500

theorem rateE_bound91 :
    rate cutE91 (40484/10^9) (42216/10^6) (27/10^8) (18/10^4)≤13347/10^6 := by
  have h : Real.sqrt cutE91 ≤ 7830071/10^8 := Real.sqrt_le_iff.mpr (by norm_num [cutE91])
  unfold rate
  norm_num [cutE91] at h ⊢
  linarith only [h]

theorem rateB_bound91 :
    rate cutB91 (576805/10^6) (374959/1000) (326/10) 142000≤133417/1000 := by
  have h : Real.sqrt cutB91≤1015269/10^7 := Real.sqrt_le_iff.mpr (by norm_num [cutB91])
  unfold rate
  norm_num [cutB91] at h ⊢
  linarith only [h]

theorem compact_EB_event91 {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
    (he : EHAt (2^91)) (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u:Filter ι),GoodBase (S i)) :
    ∀ᶠ i in (u:Filter ι),((Arithmetic.board (S i)).switched d).eval
      (fun w=>|Q symE91 (first w)*Q broadMixed91 (last w)|)≤1781/1000 := by
  let e : ℝ := 1/10^6
  let o := Mode.reverse false d
  have ho : o.Allowed := by norm_num [o,Mode.Allowed,d,Resolution.K91.d]
  have he' := eh_at_frozen (δ:=e) he (by norm_num [e,f,Resolution.K91.f])
  have hEs : ∀ x,symHi91<x→symE91 x=0 := fun x hx=>symE_zero91 hx.le
  have hBs : ∀ x,broadHi91<x→broadMixed91 x=0 := fun x hx=>broadMixed_zero91 hx.le
  have hEe : Ends symE91 := fun x hx=>hEs x (by norm_num [symHi91,symLo91] at *;linarith)
  obtain ⟨A,hA⟩ := Four.smooth_cost (b:=symHi91) symE_smooth91 hEs 7
  obtain ⟨B,hB⟩ := Four.smooth_cost (b:=broadHi91) broadMixed_smooth91 hBs 7
  have H := compact_abs_event91 (o:=o) (eps:=1/10^5) he' ho (by norm_num [e]) hS hX hA hB hEe broadMixed_ends91 hEs hBs
    (show energy497 symE91≤27/10^8 from symEnergy1_91)
    (show cumulative (deriv (deriv symE91)) 1≤18/10^4 from symEnergy2_91)
    (show energy497 broadMixed91≤326/10 from broadEnergy1_91)
    (show cumulative (deriv (deriv broadMixed91)) 1≤142000 from broadEnergy2_91)
    (w:=cutE91) (v:=cutB91) (l0:=40484/10^9) (l1:=42216/10^6)
    (m0:=576805/10^6) (m1:=374959/1000)
    (by norm_num [symHi91,symLo91]) (by norm_num [broadHi91])
    (by norm_num [cutE91]) (by norm_num [cutB91])
    (by norm_num [cutE91,symHi91,symLo91]) (by norm_num [cutB91,broadHi91])
    (by norm_num [cutE91]) (by norm_num [cutB91]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [cutE91,cutB91,symHi91,symLo91,broadHi91,e,o,Mode.loss,d,Resolution.K91.d])
    (by norm_num)
  have hEn : 0≤rate cutE91 (40484/10^9) (42216/10^6) (27/10^8) (18/10^4) := by unfold rate cutE91; positivity
  have hBn : 0≤rate cutB91 (576805/10^6) (374959/1000) (326/10) 142000 := by unfold rate cutB91; positivity
  have hprice := mul_le_mul rateE_bound91 rateB_bound91 hBn (by norm_num)
  filter_upwards [H] with i hi
  exact hi.trans (by linarith only [hprice])
#print axioms compact_EB_event91
end EHReflect.Arithmetic.Frozen91
