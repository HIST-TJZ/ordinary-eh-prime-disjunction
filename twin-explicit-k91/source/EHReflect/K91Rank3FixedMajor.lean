import EHReflect.K91Rank3Major
import EHReflect.K91NumericBase
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Limit Finset Filter Topology
open DirectMark224 Resolution.Aux224
private abbrev dLocal91 : ℝ := (Resolution.K91.d:ℝ)
private abbrev oLocal91 : Mode := Mode.reverse false dLocal91

theorem rank3_major_fixed91 {X : ℕ} (hgap : Real.log 3/Real.log X≤1/10) :
    (((3-1:ℕ).factorial):ℝ)*(oLocal91.row (board X)).eval
      (fun z=>anyRankAbs91 3 broadMixed91 (oLocal91.a z) (oLocal91.c z))≤
        ∑ j:Fin 4,Batch.incomeGeneric aux (absBatch91 X (1/100) 1 1 broadMixed91 j) false
        (boundaryPay91 (2/3) (1/2) false) (1/20) oLocal91 X 2 := by
  have ho : oLocal91.Allowed := by norm_num [oLocal91,Mode.Allowed,dLocal91,Resolution.K91.d]
  have H := anyRank_major91 (o:=oLocal91) (X:=X) (r:=3) (w:=1/20) (rho:=1/2)
    (v:=1/100) (l0:=1) (l1:=1) ho broadMixed91 (by decide)
    (by norm_num) (by norm_num) hgap (by norm_num) one_pos one_pos
  have h2 : ((((3:ℕ):ℝ)-1)/((3:ℕ):ℝ))=2/3 := by norm_num
  rw [h2] at H
  exact H
#print axioms rank3_major_fixed91
end EHReflect.Arithmetic.Frozen91
