import EHReflect.K91SlabScalarMerged
import EHReflect.K91SlabReal
import EHReflect.K91ThirdDensityShared
noncomputable section
namespace EHReflect.Resolution.K91
open EHReflect EHReflect.Limit EHReflect.Moments EHReflect.Four EHReflect.Arithmetic EHReflect.Resolution.K91Hybrid Filter Topology MeasureTheory Finset Set
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

theorem slabNormLocal_eq (n : ℕ) : slabNormLocal n=slabNorm91 n := by unfold slabNormLocal slabNorm91;ring

theorem slabPrice_exact (j : ℕ) (k : ℕ) (hk : k=1∨k=2) :
    (if k=1 then lowPrice j else weightedPrice j)*((cap3 (slabN j+7):ℝ)*(delta:ℝ)) =
      (if k=1 then (slabLow j (slabC j) (slabN j):ℝ) else (slabWeighted j (slabC j) (slabN j):ℝ))/2 := by
  have hd : (d:ℝ) ≠ 0 := by norm_num [d]
  have hu := (slabU_pos j).ne'
  have hn := (slabNorm_pos (slabN j)).ne'
  rcases hk with rfl|rfl
  · norm_num only [if_pos rfl]
    unfold lowPrice slabLow slabCoeff slabL
    push_cast
    rw [slabDen_real,←slabNormLocal_eq]
    field_simp [hd,hu,hn]
    ring
  · norm_num only [if_neg (by decide : (2:ℕ)≠1)]
    unfold weightedPrice slabWeighted slabCoeff slabL
    push_cast
    rw [slabDen_real,←slabNormLocal_eq]
    field_simp [hd,hu,hn]
    ring

theorem regularPrice_exact (k : ℕ) (hk : k=1∨k=2) :
    (if k=1 then regLowPrice else regWeightedPrice)*((1547/(3*5040):ℝ)*(delta:ℝ)) =
      if k=1 then (regLow:ℝ) else (regWeighted:ℝ) := by
  rcases hk with rfl|rfl
  · norm_num only [if_pos rfl]
    unfold regLowPrice cutP regLow
    push_cast
    ring
  · norm_num only [if_neg (by decide : (2:ℕ)≠1)]
    unfold regWeightedPrice cutP regWeighted
    push_cast
    ring


#print axioms slabNormLocal_eq
#print axioms slabPrice_exact
#print axioms regularPrice_exact
end EHReflect.Resolution.K91
