import EHReflect.K91RowGateCS
import EHReflect.K91RankProd
import EHReflect.K91RankPartnerPoint
import EHReflect.K91SmoothedProfiles
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments Set

def rankPolyMain91 (r : ℕ) (gamma : ℝ) (w : Pair) : ℝ :=
  if (first w).length=r ∧ (1/2^15:ℝ)≤least (first w) ∧ (1/2^35:ℝ)≤least (last w)
  then gamma*(first w).prod*|Q broadMixed91 (last w)| else 0

theorem rankPoly_cs91 {β : Type*} (R : Row β Pair) (hR : R.Pos)
    (r : ℕ) (hr : 0<r) {gamma : ℝ} (hg : 0≤gamma)
    {A P : ℝ} (hA : 0≤A) (hP : 0≤P)
    (hprod : R.eval (rankProd91 first last b (r-1))≤A)
    (hpartner : R.eval (fun w=>rankPartnerGate91 r (1/2^15) broadMixed91 (first w) (last w))≤P) :
    R.eval (rankPolyMain91 r gamma)≤Real.sqrt (gamma^2*A*P) := by
  classical
  let T := fun w : Pair=> (first w).length=r ∧ (1/2^15:ℝ)≤least (first w) ∧ (1/2^35:ℝ)≤least (last w)
  let T1 := fun w : Pair=> (first w).length=r-1+1 ∧ b≤least (last w)
  let T2 := fun w : Pair=> (first w).length=r ∧ (1/2^15:ℝ)≤least (first w)
  have h1 : ∀ w, T w→T1 w := by
    intro w h
    exact ⟨by dsimp [T] at h; omega, (by norm_num [b,Resolution.K91.b] : b≤1/2^35).trans h.2.2⟩
  have h2 : ∀ w, T w→T2 w := fun _ h=>⟨h.1,h.2.1⟩
  have hprodEq : (fun w=>if T1 w then ((first w).prod)^2 else 0)=rankProd91 first last b (r-1) := rfl
  have hpartEq : (fun w=>if T2 w then (Q broadMixed91 (last w))^2 else 0)=
      (fun w=>rankPartnerGate91 r (1/2^15) broadMixed91 (first w) (last w)) := rfl
  have hprod' : R.eval (fun w=>if T1 w then ((first w).prod)^2 else 0)≤A := by
    rw [hprodEq]
    exact hprod
  have hpart' : R.eval (fun w=>if T2 w then (Q broadMixed91 (last w))^2 else 0)≤P := by
    rw [hpartEq]
    exact hpartner
  change R.eval (fun w=>if T w then gamma*(first w).prod*|Q broadMixed91 (last w)| else 0)≤_
  exact row_gate_cs91 R hR T T1 T2 (fun w=> (first w).prod) (fun w=>Q broadMixed91 (last w)) gamma hA hP h1 h2 hprod' hpart' 
#print axioms rankPoly_cs91
end EHReflect.Arithmetic.Frozen91
