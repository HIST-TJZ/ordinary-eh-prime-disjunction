import EHReflect.K91OneColumn
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Limit Filter Topology Finset
open DirectMark224
open Resolution.Sharp (aux_guard224)

def localPF91 (x y : Parts) : ℝ :=
  if x.length=1 ∧ (3/3250:ℝ)≤least y then 1 else 0

theorem localPF_point91 {X Y Z : ℕ} (hY : RealColumn X Y) (hZ : RealColumn X Z)
    (hgap : Real.log 3/Real.log X≤1/10) :
    localPF91 (parts (Real.log X) Y) (parts (Real.log X) Z) ≤
      (auxLane (5563/13000)).actual (Real.log X) Y*(auxLane (3/3250)).actual (Real.log X) Z := by
  unfold localPF91
  split
  · rename_i h
    rw [aux_prime_row91 hY (by norm_num : (0:ℝ)<5563/13000) (by norm_num) hgap h.1,
      aux_unit (by norm_num : (0:ℝ)<3/3250),one_mul]
    intro p hp
    apply (least_ge (by norm_num : (3/3250:ℝ)≤1)).mp h.2
    exact List.mem_map.mpr ⟨p,mem_toList.mpr hp,rfl⟩
  · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)


#print axioms localPF_point91
end EHReflect.Arithmetic.Frozen91
