import EHReflect.K91BandRealizes
import EHReflect.K91HybridPartition
noncomputable section
namespace EHReflect.Resolution.K91Hybrid
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments

def coarseColumn91 {β : Type*} (R : Row β Pair) (F : ℝ→ℝ) (b : ℝ) : Row β Parts where
  tab := R.tab
  w := fun j => R.w j * (if (first (R.point j)).length=3 then coarsePayload F b (R.point j) else 0)
  point := fun j => first (R.point j)

theorem coarsePayload_nn (F : ℝ→ℝ) (b : ℝ) (w : Pair) :
    0≤coarsePayload F b w := by
  unfold coarsePayload
  exact mul_nonneg (mul_nonneg (by norm_num) (prodFirst_nn w)) (sq_nonneg _)

theorem coarseColumn_pos91 {β : Type*} {R : Row β Pair} (hR : R.Pos) (F : ℝ→ℝ) (b : ℝ) :
    (coarseColumn91 R F b).Pos := by
  intro j hj
  unfold coarseColumn91
  apply mul_nonneg (hR j hj)
  split
  · exact coarsePayload_nn F b _
  · exact le_rfl

theorem bandColumn_point91 (F : ℝ→ℝ) (b d : ℝ) (w : Pair) :
    (if (first w).length=3 then coarsePayload F b w else 0)*bandTest91 d (first w)
      ≤ (bandRank3 d).indicator (coarsePayload F b) w := by
  by_cases hl : (first w).length=3
  · rw [if_pos hl,bandTest91]
    by_cases hm : first w∈firstBand91 d
    · rw [indicator_of_mem hm,mul_one]
      have hn : firstVal (first w) ∈ Ioc d (2*d) := hm
      have hv : firstVal (first w)∈first w := by
        cases h : first w with
        | nil => simp [h] at hl
        | cons x xs => simp [firstVal,h]
      exact le_of_eq (indicator_of_mem (show w∈bandRank3 d from ⟨hl,firstVal (first w),hv,hn.1.le,hn.2⟩) _).symm
    · rw [indicator_of_not_mem hm,mul_zero]
      exact indicator_nonneg (fun w _ =>coarsePayload_nn F b w) _
  · rw [if_neg hl,zero_mul]
    exact indicator_nonneg (fun w _ =>coarsePayload_nn F b w) _

theorem bandColumn_le91 {β : Type*} {R : Row β Pair} (hR : R.Pos) (F : ℝ→ℝ) (b d : ℝ) :
    (coarseColumn91 R F b).eval (bandTest91 d) ≤ R.eval ((bandRank3 d).indicator (coarsePayload F b)) := by
  unfold Row.eval
  apply sum_le_sum
  intro j hj
  change (R.w j * (if (first (R.point j)).length=3 then coarsePayload F b (R.point j) else 0))*bandTest91 d (first (R.point j))≤_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (bandColumn_point91 F b d _) (hR j hj)

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair}
theorem branchBand_upper91 {a : Parts→ℝ} {F : ℝ→ℝ} {b d U : ℝ}
    (h : Realizes u (fun i=>coarseColumn91 (R i) F b) 2 a)
    (ha : AllTests a) (hs : SymmetricTest a) (hp : ∀ᶠ i in (u:Filter ι),(R i).Pos)
    (hd : 0<d) (hu : 2*d≤1)
    (hU : ∀ᶠ i in (u:Filter ι),(R i).eval ((bandRank3 d).indicator (coarsePayload F b))≤U) :
    ABudget.branchBand91 a d≤U := by
  have hc : ∀ᶠ i in (u:Filter ι),(coarseColumn91 (R i) F b).Pos :=
    hp.mono fun i hi=>coarseColumn_pos91 hi F b
  have ht := realizes_band91 h ha hs hc hd hu
  apply le_of_tendsto ht
  filter_upwards [hp,hU] with i hi hu'
  exact (bandColumn_le91 hi F b d).trans hu'

#print axioms bandColumn_le91
#print axioms branchBand_upper91
end EHReflect.Resolution.K91Hybrid
