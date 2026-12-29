import EHReflect.K91Rank3Abs
import EHReflect.K91MajorBatch
import EHReflect.FiniteCharges
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Filter Topology
open DirectMark224 Resolution.Aux224

theorem anyRank_major91 {X r : ℕ} {rho w v l0 l1 : ℝ} {o : Mode}
    (ho : o.Allowed) (G : ℝ→ℝ) (hr : 2≤r) (hw : 0<w)
    (hhead : (r:ℝ)*w≤9/10) (hgap : Real.log 3/Real.log X≤1/10)
    (hv : 0<v) (hl0 : 0<l0) (hl1 : 0<l1) :
    ((r-1).factorial:ℝ)*(o.row (board X)).eval (fun z=>anyRankAbs91 r G (o.a z) (o.c z))≤
      ∑ j:Fin 4,Batch.incomeGeneric aux (absBatch91 X v l0 l1 G j) false
        (boundaryPay91 (((r:ℝ)-1)/r) rho false) w o X (r-1) := by
  refine (anyRank_charge91 (rho:=rho) ho G hr hw hhead hgap).trans ?_
  have H := ho.charge_mono (k:=r-1)
    (F:=fun x T Z=>boundaryPay91 (((r:ℝ)-1)/r) rho false x*((auxLane w).actual (Real.log X) T*|sieve (Real.log X) G Z|))
    (G:=fun x T Z=>boundaryPay91 (((r:ℝ)-1)/r) rho false x*((auxLane w).actual (Real.log X) T*major X v l0 l1 G Z))
    (fun x T Z hx hT hZ=>mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (point hv hl0 hl1 hZ.log_pos hZ.residual G) (sq_nonneg _)) (boundaryPay_nn91 _ _ _ _))
  refine H.trans_eq ?_
  simp_rw [Batch.weighted_lastGeneric,absMajor_sum91,mul_sum]
  rw [Mode.charge_sum]
  rfl
#print axioms anyRank_major91
end EHReflect.Arithmetic
