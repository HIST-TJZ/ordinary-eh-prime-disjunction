import EHReflect.K91MajorBatch
import EHReflect.K91SmallMarkPoint
noncomputable section
namespace EHReflect.Arithmetic.DirectMark224
open Short Limit Set Finset Filter Topology Resolution.Aux224
open Resolution.Sharp (aux_guard224)

def primeAbs91 (G : ℝ→ℝ) (x y : Parts) := if x.length=1 then |Q G y| else 0
def primeSmallAbs91 (rho : ℝ) (G : ℝ→ℝ) (x y : Parts) :=
  if x.length=1 ∧ least y<rho then |Q G y| else 0

theorem aux_prime_row91 {X Y : ℕ} (hY : RealColumn X Y) {w : ℝ} (hw : 0<w) (hroom : w≤9/10)
    (hgap : Real.log 3/Real.log X≤1/10) (h1 : (parts (Real.log X) Y).length=1) :
    (auxLane w).actual (Real.log X) Y=1 := by
  have hYp := (squarefree_rank_one hY.sq).mp (by simpa only [prime_parts_length] using h1)
  have hp : w≤part (Real.log X) Y := by linarith only [hroom,(abs_le.mp hY.near).1,hgap]
  apply aux_unit hw
  intro p hh
  have he : p=Y := by simpa [hYp.primeFactors] using hh
  simpa [he] using hp

theorem primeAbs_point91 {X Y Z : ℕ} (hY : RealColumn X Y) (hZ : RealColumn X Z) {w v l0 l1 : ℝ}
    (hw : 0<w) (hroom : w≤9/10) (hgap : Real.log 3/Real.log X≤1/10)
    (hv : 0<v) (hl0 : 0<l0) (hl1 : 0<l1) (G : ℝ→ℝ) :
    primeAbs91 G (parts (Real.log X) Y) (parts (Real.log X) Z)≤
      (auxLane w).actual (Real.log X) Y*major X v l0 l1 G Z := by
  unfold primeAbs91
  split
  · rename_i h1
    rw [aux_prime_row91 hY hw hroom hgap h1,one_mul]
    exact point hv hl0 hl1 hY.log_pos hZ.residual G
  · exact mul_nonneg (sq_nonneg _) (absMajor_nn91_local hY.log_pos hl0 hl1 G)
where
  absMajor_nn91_local {X Y : ℕ} {w l0 l1 : ℝ} (hl : 0<Real.log X) (hl0 : 0<l0) (hl1 : 0<l1) (F : ℝ→ℝ) :
      0≤major X w l0 l1 F Y := by
    unfold major
    rw [singleton_read,singleton_read]
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (mul_nonneg (by positivity) (sq_nonneg _)))
      (batchQ_nn hl1 hl _)) (batchR_nn hl1 hl)

theorem primeSmallAbs_point91 {X Y Z : ℕ} (hY : RealColumn X Y) (hZ : RealColumn X Z)
    {w rho l1 : ℝ} (hw : 0<w) (hroom : w≤9/10) (hgap : Real.log 3/Real.log X≤1/10)
    (hrho : rho≤1) (hl1 : 0<l1) (G : ℝ→ℝ) :
    primeSmallAbs91 rho G (parts (Real.log X) Y) (parts (Real.log X) Z)≤
      (auxLane w).actual (Real.log X) Y*((markedQ X rho l1 G).read (Real.log X) Z+
        (markedR X rho l1).read (Real.log X) Z) := by
  unfold primeSmallAbs91
  split
  · rename_i h1
    rw [aux_prime_row91 hY hw hroom hgap h1.1,one_mul]
    apply point_small91 hl1 hY.log_pos hZ.residual G
    by_contra! h
    have h' : rho≤least (parts (Real.log X) Z) := by
      apply (least_ge hrho).mpr
      intro t ht
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
      exact h p (mem_toList.mp hp)
    exact (not_lt_of_ge h') h1.2
  · exact mul_nonneg (sq_nonneg _) (add_nonneg (batchQ_nn hl1 hY.log_pos _) (batchR_nn hl1 hY.log_pos))

#print axioms primeAbs_point91
#print axioms primeSmallAbs_point91
end EHReflect.Arithmetic.DirectMark224
