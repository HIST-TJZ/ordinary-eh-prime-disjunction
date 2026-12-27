import EHReflect.ABudgetPositive898Actual
import EHReflect.RadiusFlex45A9Q35Gate
import EHReflect.RadiusConclusion
noncomputable section
namespace EHReflect.Resolution.ABudgetPositive898
open Path Tower Tilt StandardProblem
theorem plan898 : CompactPlan 2 0 25 61 :=
  ⟨rfl,by decide,Localize.compact_boundary25,by decide⟩
theorem funding898 : ABudgetOppSplit.Budget 14 61 12 91 244 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
theorem mesh898 : Radius.MeshFlex45A9Q35 9 16 46 35 61 512 := by
  exact ⟨by decide,by decide,by norm_num [Path.width,Path.band,Path.rad],
    by norm_num [Path.width,Path.band,Path.rad],
    by norm_num [Path.band,Path.rad,Four.dy],by decide,by decide,by decide,by decide,by decide,by decide⟩
theorem closed898q35 : FixedResult (1 - 1/((2^898:ℕ):ℝ)) :=
  sufficient (by norm_num [Path.band,Path.rad,Four.dy]) (by decide) mesh898.retainGate
    plan898 funding898 (A:=62) (by decide) (by decide) (by decide)
    Radius.left_bend Radius.right_bend (e:=898) (by decide)
#print axioms closed898q35
end EHReflect.Resolution.ABudgetPositive898
