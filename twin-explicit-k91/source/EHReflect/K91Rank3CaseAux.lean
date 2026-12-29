import EHReflect.K91Rank3Ready
import EHReflect.K91BoundaryBatchEvent
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Filter Topology
open DirectMark224 Resolution.Aux224

theorem rank3_case_aux91 {ι : Type*} {u : Filter ι} {S : ι→ℕ} {o : Mode} {e : ℝ}
    (he : EHAt (stride224 e)) (ho : o.Allowed) (he0 : 0<e)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in u,GoodBase (S i))
    (hroom : (2/3:ℝ)+(1/100+2*broadHi91)+2*(1/20)≤1-o.loss-e) :
    ∀ᶠ i in u,∀ j∈(Finset.univ : Finset (Fin 4)),
      Batch.incomeGeneric aux (absBatch91 (S i) (1/100) 1 1 broadMixed91 j) false
        (boundaryPay91 (2/3) (1/2) false) (1/20) o (S i) 2≤
          (101/100)/(1/20)*absE91 (326/10) 142000 (1/100) 1 1 1 j*(2/3)^2+1 := by
  obtain ⟨B,hReady⟩ := rank3_ready91 he
  apply (eventually_all_finset _).mpr
  intro j _
  have H := boundaryBatch_event91 (u:=u) (S:=S) (δ:=e)
    (T:=2/3) (rho:=1/2) (w:=1/20) (J:=fun X=>absBatch91 X (1/100) 1 1 broadMixed91 j)
    (k:=1) (eps:=1) (M:=absM91 B (1/100) 1 1 j) (W:=1/100+2*broadHi91)
    (E:=absE91 (326/10) 142000 (1/100) 1 1 1 j)
    false he ho he0 hS hX (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hReady j) hroom one_pos
  simpa using H
#print axioms rank3_case_aux91
end EHReflect.Arithmetic
